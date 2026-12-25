/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.Filter.Extr
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Dual
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.FenchelRockafellar
import TauCeti.Analysis.Convex.SupportFunction
import TauCeti.Geometry.Convex.Cone.Farkas
import TauCeti.LinearAlgebra.Matrix.QuadraticForm
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Strong duality for convex quadratic programs

Let `Q` be a real positive semidefinite matrix, `A` and `E` real matrices, and `c`, `b`, `d`
vectors. The *convex quadratic program* with these data and its *dual program* are

* minimize `x ⬝ᵥ Q *ᵥ x / 2 + c ⬝ᵥ x` over the `x` with `A *ᵥ x ≤ b` and `E *ᵥ x = d`;
* maximize `-(z ⬝ᵥ Q *ᵥ z / 2) - y ⬝ᵥ b - w ⬝ᵥ d` over the `(z, y, w)` with `0 ≤ y` and
  `Q *ᵥ z + c + y ᵥ* A + w ᵥ* E = 0`.

No strictly feasible point is needed, and `Q` may be singular. If one of the two programs has a
feasible point, their values in `EReal` agree. If the primal program is feasible and bounded below,
both programs attain their common value. A feasible pair is optimal exactly when `Q *ᵥ x = Q *ᵥ z`
and `y` is complementary to the slack `b - A *ᵥ x`. For `Q = 0` these are statements about linear
programs.

## Main results

* `Matrix.IsSymm.quadraticProgram_sub_dual_eq`: the duality gap of a feasible pair.
* `Matrix.PosSemidef.quadraticProgram_dual_le_primal`: weak duality.
* `Matrix.PosSemidef.exists_quadraticProgram_dual_of_primal_lower_bound` and
  `Matrix.PosSemidef.exists_quadraticProgram_primal_of_dual_upper_bound`: a bound on the values of
  one feasible program is attained or improved by a feasible point of the other.
* `Matrix.PosSemidef.quadraticProgramming_iInf_eq_iSup`: equality of the values in `EReal`.
* `Matrix.PosSemidef.quadraticProgramming_duality`: attainment in both programs, and
  complementary slackness.
* `Matrix.PosSemidef.isMinOn_quadraticProgram_iff`: the Karush–Kuhn–Tucker conditions
  characterize the minimizers.

## References

* W. S. Dorn, *Duality in quadratic programming*, Quarterly of Applied Mathematics 18 (1960),
  155–162.
* M. Frank and P. Wolfe, *An algorithm for quadratic programming*, Naval Research Logistics
  Quarterly 3 (1956), 95–110, for the attainment of the primal value.
* S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  §§4.4 and 5.2.4.
-/

public section

open TauCeti Set

namespace Matrix

variable {ι I J : Type*} [Fintype ι] [Fintype I] [Fintype J]

/-- **The duality gap of a quadratic program.** For a symmetric matrix `Q` over a field with
`2 ≠ 0`, a point `x` with `E *ᵥ x = d` and a triple `(z, y, w)` with
`Q *ᵥ z + c + y ᵥ* A + w ᵥ* E = 0`, the primal objective at `x` minus the dual objective at
`(z, y, w)` is `(x - z) ⬝ᵥ Q *ᵥ (x - z) / 2 + y ⬝ᵥ (b - A *ᵥ x)`. -/
theorem IsSymm.quadraticProgram_sub_dual_eq {K : Type*} [Field K] [NeZero (2 : K)]
    {Q : Matrix ι ι K} (hQ : Q.IsSymm) {c : ι → K} {A : Matrix I ι K} (b : I → K)
    {E : Matrix J ι K} {d : J → K} {x z : ι → K} {y : I → K} {w : J → K} (hE : E *ᵥ x = d)
    (hstat : Q *ᵥ z + c + y ᵥ* A + w ᵥ* E = 0) :
    x ⬝ᵥ Q *ᵥ x / 2 + c ⬝ᵥ x - (-(z ⬝ᵥ Q *ᵥ z / 2) - y ⬝ᵥ b - w ⬝ᵥ d) =
      (x - z) ⬝ᵥ Q *ᵥ (x - z) / 2 + y ⬝ᵥ (b - A *ᵥ x) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have h := congrArg (· ⬝ᵥ x) hstat
  simp only [add_dotProduct, zero_dotProduct, ← dotProduct_mulVec, hE] at h
  rw [dotProduct_comm (Q *ᵥ z) x] at h
  rw [hQ.sub_dotProduct_mulVec_sub, dotProduct_sub]
  field_simp
  linear_combination 2 * h

namespace PosSemidef

variable {Q : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix I ι ℝ} {b : I → ℝ} {E : Matrix J ι ℝ}
  {d : J → ℝ} {x z : ι → ℝ} {y : I → ℝ} {w : J → ℝ}

/-- **Weak duality for convex quadratic programs.** The dual objective at a dual-feasible point is
at most the primal objective at a primal-feasible point. -/
theorem quadraticProgram_dual_le_primal (hQ : Q.PosSemidef) (hA : A *ᵥ x ≤ b) (hE : E *ᵥ x = d)
    (hy : 0 ≤ y) (hstat : Q *ᵥ z + c + y ᵥ* A + w ᵥ* E = 0) :
    -(z ⬝ᵥ Q *ᵥ z / 2) - y ⬝ᵥ b - w ⬝ᵥ d ≤ x ⬝ᵥ Q *ᵥ x / 2 + c ⬝ᵥ x := by
  have hgap := hQ.isHermitian.isSymm.quadraticProgram_sub_dual_eq b hE hstat
  have hquad : 0 ≤ (x - z) ⬝ᵥ Q *ᵥ (x - z) := hQ.dotProduct_mulVec_nonneg (x - z)
  have hslack : 0 ≤ y ⬝ᵥ (b - A *ᵥ x) := dotProduct_nonneg_of_nonneg hy (sub_nonneg.2 hA)
  linarith

/-- **Complementary slackness for convex quadratic programs.** At a primal-feasible point `x` and
a dual-feasible point `(z, y, w)`, the objectives agree exactly when `Q *ᵥ x = Q *ᵥ z` and every
product of a multiplier `y i` with the slack `(b - A *ᵥ x) i` vanishes. -/
theorem quadraticProgram_primal_eq_dual_iff (hQ : Q.PosSemidef) (hA : A *ᵥ x ≤ b)
    (hE : E *ᵥ x = d) (hy : 0 ≤ y) (hstat : Q *ᵥ z + c + y ᵥ* A + w ᵥ* E = 0) :
    x ⬝ᵥ Q *ᵥ x / 2 + c ⬝ᵥ x = -(z ⬝ᵥ Q *ᵥ z / 2) - y ⬝ᵥ b - w ⬝ᵥ d ↔
      Q *ᵥ x = Q *ᵥ z ∧ ∀ i, y i * (b - A *ᵥ x) i = 0 := by
  have hquad : 0 ≤ (x - z) ⬝ᵥ Q *ᵥ (x - z) := hQ.dotProduct_mulVec_nonneg (x - z)
  have hslack : ∀ i ∈ Finset.univ, 0 ≤ y i * (b - A *ᵥ x) i :=
    fun i _ ↦ mul_nonneg (hy i) (sub_nonneg.2 (hA i))
  have hker : (x - z) ⬝ᵥ Q *ᵥ (x - z) = 0 ↔ Q *ᵥ x = Q *ᵥ z := by
    rw [← sub_eq_zero (a := Q *ᵥ x), ← mulVec_sub]
    exact hQ.dotProduct_mulVec_zero_iff
  have hcompl : y ⬝ᵥ (b - A *ᵥ x) = 0 ↔ ∀ i, y i * (b - A *ᵥ x) i = 0 := by
    simpa [dotProduct] using Finset.sum_eq_zero_iff_of_nonneg hslack
  rw [← sub_eq_zero, hQ.isHermitian.isSymm.quadraticProgram_sub_dual_eq b hE hstat,
    ← hker, ← hcompl]
  have hy' : 0 ≤ y ⬝ᵥ (b - A *ᵥ x) := Finset.sum_nonneg hslack
  constructor
  · intro h
    constructor <;> linarith
  · rintro ⟨h, h'⟩
    rw [h, h', zero_div, zero_add]

/-- The real epigraph of the objective of a convex quadratic program is convex. -/
private lemma convex_epigraph_quadraticProgram (hQ : Q.PosSemidef) (c : ι → ℝ) :
    Convex ℝ {p : (ι → ℝ) × ℝ | ((p.1 ⬝ᵥ Q *ᵥ p.1 / 2 + c ⬝ᵥ p.1 : ℝ) : EReal) ≤ p.2} := by
  classical
  have hquad := (convexOn_dotProduct_mulVec_self fun v ↦ hQ.dotProduct_mulVec_nonneg v).smul
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hlin := (dotProductEquiv ℝ ι c).convexOn convex_univ
  have hconv : ConvexOn ℝ univ fun x : ι → ℝ ↦ x ⬝ᵥ Q *ᵥ x / 2 + c ⬝ᵥ x :=
    (hquad.add hlin).congr fun x _ ↦ by
      simp only [Pi.add_apply, smul_eq_mul, dotProductEquiv_apply_apply]
      ring
  exact hconv.convex_epigraph_coe

/-- Fenchel–Rockafellar duality for a convex quadratic objective on a convex set: a lower bound `L`
splits, for some vector `v`, into a bound on `-v` over the set and a bound on `v` minus the
objective over the whole space. -/
private lemma exists_forall_le_and_forall_le (hQ : Q.PosSemidef) {C : Set (ι → ℝ)}
    (hC : Convex ℝ C) (hne : C.Nonempty) {L : ℝ}
    (hL : ∀ x ∈ C, L ≤ x ⬝ᵥ Q *ᵥ x / 2 + c ⬝ᵥ x) :
    ∃ (v : ι → ℝ) (r s : ℝ), (∀ x ∈ C, -v ⬝ᵥ x ≤ r) ∧
      (∀ x, v ⬝ᵥ x - (x ⬝ᵥ Q *ᵥ x / 2 + c ⬝ᵥ x) ≤ s) ∧ L ≤ -r - s := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  set g : (ι → ℝ) → EReal := fun x ↦ ((x ⬝ᵥ Q *ᵥ x / 2 + c ⬝ᵥ x : ℝ) : EReal)
  have hcont : Continuous fun x : ι → ℝ ↦ x ⬝ᵥ Q *ᵥ x / 2 + c ⬝ᵥ x := by fun_prop
  obtain ⟨u, hu⟩ := exists_iInf_add_eq_neg_fenchelConjugate_sub_of_continuousAt
    (convex_epigraph_constraintIndicator hC) (hQ.convex_epigraph_quadraticProgram c)
    (ContinuousLinearMap.id ℝ (ι → ℝ)) (x₀ := x₀) (by simp [hx₀]) (EReal.coe_ne_top _)
    (continuous_coe_real_ereal.comp hcont).continuousAt
  simp only [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_apply,
    fenchelConjugate_constraintIndicator] at hu
  set r := supportFunction (topDualPairing ℝ (ι → ℝ)).flip C (-u)
  set s := fenchelConjugate (topDualPairing ℝ (ι → ℝ)).flip g u
  -- The dual value is at least `L`, so both conjugates are real numbers.
  have hLrs : (L : EReal) ≤ -r - s := by
    refine le_of_le_of_eq (le_iInf fun x ↦ ?_) hu
    by_cases hx : x ∈ C
    · rw [constraintIndicator_of_mem hx, zero_add]
      exact EReal.coe_le_coe (hL x hx)
    · simp [hx]
  have hrb : r ≠ ⊥ := supportFunction_ne_bot _ ⟨x₀, hx₀⟩ _
  have hsb : s ≠ ⊥ := fenchelConjugate_ne_bot _ (x := x₀) (EReal.coe_ne_top _) _
  have hrt : r ≠ ⊤ := fun h ↦ by simp [h] at hLrs
  have hst : s ≠ ⊤ := fun h ↦ by simp [h] at hLrs
  -- `v` represents the functional `u` for the dot product.
  obtain ⟨v, hv⟩ := (dotProductEquiv ℝ ι).surjective u.toLinearMap
  have hv (x : ι → ℝ) : u x = v ⬝ᵥ x := (LinearMap.congr_fun hv x).symm
  refine ⟨v, r.toReal, s.toReal, fun x hx ↦ ?_, fun x ↦ ?_, ?_⟩
  · have h : (((-u) x : ℝ) : EReal) ≤ r :=
      le_supportFunction (topDualPairing ℝ (ι → ℝ)).flip hx (-u)
    rw [← EReal.coe_toReal hrt hrb, EReal.coe_le_coe_iff, _root_.neg_apply, hv] at h
    rwa [neg_dotProduct]
  · have h : ((u x : ℝ) : EReal) - g x ≤ s :=
      sub_le_fenchelConjugate (topDualPairing ℝ (ι → ℝ)).flip g x u
    rwa [← EReal.coe_toReal hst hsb, ← EReal.coe_sub, EReal.coe_le_coe_iff, hv] at h
  · rw [← EReal.coe_toReal hrt hrb, ← EReal.coe_toReal hst hsb] at hLrs
    exact_mod_cast hLrs

omit [Fintype I] [Fintype J] in
/-- The feasible set of a system of linear inequalities and equations is convex. -/
private lemma convex_setOf_mulVec_le_and_mulVec_eq (A : Matrix I ι ℝ) (b : I → ℝ)
    (E : Matrix J ι ℝ) (d : J → ℝ) : Convex ℝ {x | A *ᵥ x ≤ b ∧ E *ᵥ x = d} :=
  ((convex_Iic b).linear_preimage A.mulVecLin).inter
    ((convex_singleton d).linear_preimage E.mulVecLin)

/-- If a convex quadratic program is feasible and its objective is at least `L` on the feasible
set, then the dual objective is at least `L` at some dual-feasible point. -/
theorem exists_quadraticProgram_dual_of_primal_lower_bound (hQ : Q.PosSemidef) {L : ℝ}
    (hfeas : ∃ x, A *ᵥ x ≤ b ∧ E *ᵥ x = d)
    (hL : ∀ x, A *ᵥ x ≤ b → E *ᵥ x = d → L ≤ x ⬝ᵥ Q *ᵥ x / 2 + c ⬝ᵥ x) :
    ∃ z y w, 0 ≤ y ∧ Q *ᵥ z + c + y ᵥ* A + w ᵥ* E = 0 ∧
      L ≤ -(z ⬝ᵥ Q *ᵥ z / 2) - y ⬝ᵥ b - w ⬝ᵥ d := by
  obtain ⟨v, r, s, hr, hs, hLrs⟩ := hQ.exists_forall_le_and_forall_le
    (convex_setOf_mulVec_le_and_mulVec_eq A b E d) hfeas fun x hx ↦ hL x hx.1 hx.2
  -- Farkas' lemma turns the bound over the feasible set into multipliers.
  obtain ⟨y, hy, w, hyw, hyr⟩ :=
    (forall_dotProduct_le_iff_exists_vecMul_add_vecMul_eq A b E d (-v) r hfeas).1
      fun x hA hE ↦ hr x ⟨hA, hE⟩
  -- The bound over the whole space puts `v - c` in the range of `Q`.
  obtain ⟨z, hz, hzs⟩ :=
    (hQ.forall_dotProduct_sub_dotProduct_mulVec_div_two_le_iff (b := v - c) (r := s)).1
      fun x ↦ by linarith [hs x, sub_dotProduct v c x]
  refine ⟨z, y, w, hy, ?_, by linarith⟩
  rw [add_assoc, hyw, hz]
  abel

/-- The quadratic form of `fromBlocks Q 0 0 0` is the quadratic form of `Q` on the first block. -/
private lemma sumElim_dotProduct_fromBlocks_mulVec {κ : Type*} [Fintype κ] (Q : Matrix ι ι ℝ)
    (z : ι → ℝ) (q : κ → ℝ) :
    Sum.elim z q ⬝ᵥ (fromBlocks Q 0 0 0 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) *ᵥ Sum.elim z q =
      z ⬝ᵥ Q *ᵥ z := by
  simp [fromBlocks_mulVec]

omit [Fintype ι] in
/-- Bordering a positive semidefinite matrix by zeros gives a positive semidefinite matrix. -/
private lemma fromBlocks_zero [Finite ι] {κ : Type*} [Finite κ] (hQ : Q.PosSemidef) :
    (fromBlocks Q 0 0 0 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ).PosSemidef := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  refine .of_dotProduct_mulVec_nonneg
    (hQ.isHermitian.fromBlocks conjTranspose_zero isHermitian_zero) fun p ↦ ?_
  rw [star_trivial, ← Sum.elim_comp_inl_inr p, sumElim_dotProduct_fromBlocks_mulVec]
  exact hQ.dotProduct_mulVec_nonneg _

/-- The dual of a convex quadratic program, as a convex quadratic program in the block vector
`(z, y, w)`: a lower bound `L` for its objective has multipliers `s` and `u`. -/
private lemma exists_multipliers_of_dual_lower_bound (hQ : Q.PosSemidef) {L : ℝ}
    (hfeas : ∃ z y w, 0 ≤ y ∧ Q *ᵥ z + c + y ᵥ* A + w ᵥ* E = 0)
    (hL : ∀ z y w, 0 ≤ y → Q *ᵥ z + c + y ᵥ* A + w ᵥ* E = 0 →
      L ≤ z ⬝ᵥ Q *ᵥ z / 2 + (y ⬝ᵥ b + w ⬝ᵥ d)) :
    ∃ (z : ι → ℝ) (s : I → ℝ) (u : ι → ℝ), 0 ≤ s ∧ Q *ᵥ z + Q *ᵥ u = 0 ∧
      b - s + A *ᵥ u = 0 ∧ d + E *ᵥ u = 0 ∧ L ≤ -(z ⬝ᵥ Q *ᵥ z / 2) + u ⬝ᵥ c := by
  classical
  let A' : Matrix I (ι ⊕ I ⊕ J) ℝ := fromCols 0 (fromCols (-1) 0)
  let E' : Matrix ι (ι ⊕ I ⊕ J) ℝ := fromCols Q (fromCols Aᵀ Eᵀ)
  have hsplit (p : ι ⊕ I ⊕ J → ℝ) : ∃ z y w, p = Sum.elim z (Sum.elim y w) :=
    ⟨p ∘ Sum.inl, p ∘ Sum.inr ∘ Sum.inl, p ∘ Sum.inr ∘ Sum.inr, by ext (i | i | i) <;> rfl⟩
  have hA' (z : ι → ℝ) (y : I → ℝ) (w : J → ℝ) :
      A' *ᵥ Sum.elim z (Sum.elim y w) = -y := by
    simp [A', neg_mulVec]
  have hE' (z : ι → ℝ) (y : I → ℝ) (w : J → ℝ) :
      E' *ᵥ Sum.elim z (Sum.elim y w) = -c ↔ Q *ᵥ z + c + y ᵥ* A + w ᵥ* E = 0 := by
    simp only [E', fromCols_mulVec_sumElim, mulVec_transpose, eq_neg_iff_add_eq_zero]
    rw [show Q *ᵥ z + (y ᵥ* A + w ᵥ* E) + c = Q *ᵥ z + c + y ᵥ* A + w ᵥ* E by abel]
  obtain ⟨z₀, y₀, w₀, hy₀, h₀⟩ := hfeas
  obtain ⟨p, s, u, hs, hstat, hval⟩ :=
    hQ.fromBlocks_zero.exists_quadraticProgram_dual_of_primal_lower_bound (A := A') (b := 0)
      (E := E') (d := -c) (c := Sum.elim 0 (Sum.elim b d)) (L := L)
      ⟨Sum.elim z₀ (Sum.elim y₀ w₀), by simpa [hA'] using hy₀, (hE' _ _ _).2 h₀⟩ fun p hpA hpE ↦ by
        obtain ⟨z, y, w, rfl⟩ := hsplit p
        rw [sumElim_dotProduct_fromBlocks_mulVec, sumElim_dotProduct_sumElim,
          sumElim_dotProduct_sumElim, zero_dotProduct, zero_add, dotProduct_comm b,
          dotProduct_comm d]
        exact hL z y w (by simpa [hA'] using hpA) ((hE' _ _ _).1 hpE)
  obtain ⟨z, y, w, rfl⟩ := hsplit p
  have hcol : u ᵥ* Q = Q *ᵥ u := by rw [← mulVec_transpose, hQ.isHermitian.isSymm.eq]
  refine ⟨z, s, u, hs, funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun j ↦ ?_, ?_⟩
  · simpa [A', E', fromBlocks_mulVec, vecMul_fromCols, hcol] using congrFun hstat (Sum.inl i)
  · simpa [A', E', fromBlocks_mulVec, vecMul_fromCols, vecMul_transpose, vecMul_neg,
      ← sub_eq_add_neg] using congrFun hstat (Sum.inr (Sum.inl i))
  · simpa [A', E', fromBlocks_mulVec, vecMul_fromCols, vecMul_transpose] using
      congrFun hstat (Sum.inr (Sum.inr j))
  · rwa [sumElim_dotProduct_fromBlocks_mulVec, dotProduct_zero, sub_zero, dotProduct_neg,
      sub_neg_eq_add] at hval

/-- If the dual of a convex quadratic program is feasible and its objective is at most `U` on the
dual-feasible set, then the primal objective is at most `U` at some primal-feasible point. -/
theorem exists_quadraticProgram_primal_of_dual_upper_bound (hQ : Q.PosSemidef) {U : ℝ}
    (hfeas : ∃ z y w, 0 ≤ y ∧ Q *ᵥ z + c + y ᵥ* A + w ᵥ* E = 0)
    (hU : ∀ z y w, 0 ≤ y → Q *ᵥ z + c + y ᵥ* A + w ᵥ* E = 0 →
      -(z ⬝ᵥ Q *ᵥ z / 2) - y ⬝ᵥ b - w ⬝ᵥ d ≤ U) :
    ∃ x, A *ᵥ x ≤ b ∧ E *ᵥ x = d ∧ x ⬝ᵥ Q *ᵥ x / 2 + c ⬝ᵥ x ≤ U := by
  classical
  -- The multipliers of the dual program say that `-u` is primal feasible with slack `s`.
  obtain ⟨z, s, u, hs, hz, hb, hd, hval⟩ :=
    hQ.exists_multipliers_of_dual_lower_bound (L := -U) (b := b) (d := d) hfeas
      fun z y w hy hstat ↦ by linarith [hU z y w hy hstat]
  have hzu : z ⬝ᵥ Q *ᵥ z = u ⬝ᵥ Q *ᵥ u := by
    rw [eq_neg_of_add_eq_zero_left hz, dotProduct_neg, hQ.isHermitian.isSymm.dotProduct_mulVec_comm,
      eq_neg_of_add_eq_zero_left hz, dotProduct_neg, neg_neg]
  refine ⟨-u, ?_, ?_, ?_⟩
  · rw [mulVec_neg, ← eq_neg_of_add_eq_zero_left hb]
    exact sub_le_self b hs
  · rw [mulVec_neg, ← eq_neg_of_add_eq_zero_left hd]
  · rw [hzu, dotProduct_comm u c] at hval
    rw [mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, dotProduct_neg]
    linarith

/-- **Strong duality for convex quadratic programs, in `EReal`.** If the primal or the dual program
is feasible, their values agree. Here an infeasible primal program has value `⊤`, and an infeasible
dual program has value `⊥`. If neither program is feasible, the values are `⊤` and `⊥`. -/
theorem quadraticProgramming_iInf_eq_iSup (hQ : Q.PosSemidef)
    (hfeas : (∃ x, A *ᵥ x ≤ b ∧ E *ᵥ x = d) ∨
      ∃ z y w, 0 ≤ y ∧ Q *ᵥ z + c + y ᵥ* A + w ᵥ* E = 0) :
    (⨅ (x : ι → ℝ) (_ : A *ᵥ x ≤ b ∧ E *ᵥ x = d), ((x ⬝ᵥ Q *ᵥ x / 2 + c ⬝ᵥ x : ℝ) : EReal)) =
      ⨆ (z : ι → ℝ) (y : I → ℝ) (w : J → ℝ)
        (_ : 0 ≤ y ∧ Q *ᵥ z + c + y ᵥ* A + w ᵥ* E = 0),
        ((-(z ⬝ᵥ Q *ᵥ z / 2) - y ⬝ᵥ b - w ⬝ᵥ d : ℝ) : EReal) := by
  refine le_antisymm ?_ (iSup_le fun z ↦ iSup_le fun y ↦ iSup_le fun w ↦ iSup_le fun h ↦
    le_iInf₂ fun x hx ↦ EReal.coe_le_coe (hQ.quadraticProgram_dual_le_primal hx.1 hx.2 h.1 h.2))
  rcases hfeas with hP | hD
  · refine EReal.ge_of_forall_gt_iff_ge.1 fun L hL ↦ ?_
    obtain ⟨z, y, w, hy, hstat, hval⟩ := hQ.exists_quadraticProgram_dual_of_primal_lower_bound hP
      fun x hA hE ↦ EReal.coe_le_coe_iff.1 (hL.le.trans (iInf₂_le x ⟨hA, hE⟩))
    refine (EReal.coe_le_coe hval).trans ?_
    exact le_iSup_of_le z <| le_iSup_of_le y <| le_iSup_of_le w <|
      le_iSup_of_le ⟨hy, hstat⟩ le_rfl
  · refine EReal.le_of_forall_lt_iff_le.1 fun U hU ↦ ?_
    obtain ⟨x, hA, hE, hval⟩ := hQ.exists_quadraticProgram_primal_of_dual_upper_bound hD
      (U := U) fun z y w hy hstat ↦ by
        refine EReal.coe_le_coe_iff.1 (le_trans ?_ hU.le)
        exact le_iSup_of_le z <| le_iSup_of_le y <| le_iSup_of_le w <|
          le_iSup_of_le ⟨hy, hstat⟩ le_rfl
    exact (iInf₂_le x ⟨hA, hE⟩).trans (EReal.coe_le_coe hval)

/-- **Strong duality for convex quadratic programs.** If a convex quadratic program is feasible and
its objective is bounded below on the feasible set, then the program has a minimizer, its dual has
a maximizer, and the two values agree. A primal-feasible point `x` and a dual-feasible point
`(z, y, w)` have equal objectives exactly when `Q *ᵥ x = Q *ᵥ z` and every product of a multiplier
`y i` with the slack `(b - A *ᵥ x) i` vanishes. -/
theorem quadraticProgramming_duality (hQ : Q.PosSemidef)
    (hfeas : ∃ x, A *ᵥ x ≤ b ∧ E *ᵥ x = d)
    (hbdd : ∃ L : ℝ, ∀ x, A *ᵥ x ≤ b → E *ᵥ x = d → L ≤ x ⬝ᵥ Q *ᵥ x / 2 + c ⬝ᵥ x) :
    (∃ x z y w, (A *ᵥ x ≤ b ∧ E *ᵥ x = d) ∧ (0 ≤ y ∧ Q *ᵥ z + c + y ᵥ* A + w ᵥ* E = 0) ∧
      x ⬝ᵥ Q *ᵥ x / 2 + c ⬝ᵥ x = -(z ⬝ᵥ Q *ᵥ z / 2) - y ⬝ᵥ b - w ⬝ᵥ d ∧
      IsMinOn (fun x' ↦ x' ⬝ᵥ Q *ᵥ x' / 2 + c ⬝ᵥ x') {x' | A *ᵥ x' ≤ b ∧ E *ᵥ x' = d} x ∧
      IsMaxOn (fun p : (ι → ℝ) × (I → ℝ) × (J → ℝ) ↦
          -(p.1 ⬝ᵥ Q *ᵥ p.1 / 2) - p.2.1 ⬝ᵥ b - p.2.2 ⬝ᵥ d)
        {p | 0 ≤ p.2.1 ∧ Q *ᵥ p.1 + c + p.2.1 ᵥ* A + p.2.2 ᵥ* E = 0} (z, y, w)) ∧
      ∀ x z y w, A *ᵥ x ≤ b → E *ᵥ x = d → 0 ≤ y → Q *ᵥ z + c + y ᵥ* A + w ᵥ* E = 0 →
        (x ⬝ᵥ Q *ᵥ x / 2 + c ⬝ᵥ x = -(z ⬝ᵥ Q *ᵥ z / 2) - y ⬝ᵥ b - w ⬝ᵥ d ↔
          Q *ᵥ x = Q *ᵥ z ∧ ∀ i, y i * (b - A *ᵥ x) i = 0) := by
  refine ⟨?_, fun _ _ _ _ ↦ hQ.quadraticProgram_primal_eq_dual_iff⟩
  let values := (fun x ↦ x ⬝ᵥ Q *ᵥ x / 2 + c ⬝ᵥ x) '' {x | A *ᵥ x ≤ b ∧ E *ᵥ x = d}
  have hne : values.Nonempty := Set.Nonempty.image _ hfeas
  have hbelow : BddBelow values := by
    obtain ⟨L, hL⟩ := hbdd
    exact ⟨L, forall_mem_image.2 fun x hx ↦ hL x hx.1 hx.2⟩
  -- Some dual point is at least the infimum of the primal values, hence is a maximizer; some
  -- primal point is at most the value there.
  obtain ⟨z, y, w, hy, hstat, hval⟩ := hQ.exists_quadraticProgram_dual_of_primal_lower_bound
    hfeas fun x hA hE ↦ csInf_le hbelow (mem_image_of_mem _ ⟨hA, hE⟩)
  have hmax (z' : ι → ℝ) (y' : I → ℝ) (w' : J → ℝ) (hy' : 0 ≤ y')
      (hstat' : Q *ᵥ z' + c + y' ᵥ* A + w' ᵥ* E = 0) :
      -(z' ⬝ᵥ Q *ᵥ z' / 2) - y' ⬝ᵥ b - w' ⬝ᵥ d ≤ -(z ⬝ᵥ Q *ᵥ z / 2) - y ⬝ᵥ b - w ⬝ᵥ d :=
    (le_csInf hne <| forall_mem_image.2 fun _ hx ↦
      hQ.quadraticProgram_dual_le_primal hx.1 hx.2 hy' hstat').trans hval
  obtain ⟨x, hA, hE, hcost⟩ :=
    hQ.exists_quadraticProgram_primal_of_dual_upper_bound ⟨z, y, w, hy, hstat⟩ hmax
  exact ⟨x, z, y, w, ⟨hA, hE⟩, ⟨hy, hstat⟩,
    hcost.antisymm (hQ.quadraticProgram_dual_le_primal hA hE hy hstat),
    isMinOn_iff.2 fun x' hx' ↦
      hcost.trans (hQ.quadraticProgram_dual_le_primal hx'.1 hx'.2 hy hstat),
    isMaxOn_iff.2 fun p hp ↦ hmax p.1 p.2.1 p.2.2 hp.1 hp.2⟩

/-- **The Karush–Kuhn–Tucker conditions for convex quadratic programs.** A feasible point `x` is a
minimizer exactly when there are multipliers `0 ≤ y` and `w` with
`Q *ᵥ x + c + y ᵥ* A + w ᵥ* E = 0` and `y i * (b - A *ᵥ x) i = 0` for every `i`. -/
theorem isMinOn_quadraticProgram_iff (hQ : Q.PosSemidef) (hA : A *ᵥ x ≤ b) (hE : E *ᵥ x = d) :
    IsMinOn (fun x' ↦ x' ⬝ᵥ Q *ᵥ x' / 2 + c ⬝ᵥ x') {x' | A *ᵥ x' ≤ b ∧ E *ᵥ x' = d} x ↔
      ∃ y w, 0 ≤ y ∧ Q *ᵥ x + c + y ᵥ* A + w ᵥ* E = 0 ∧ ∀ i, y i * (b - A *ᵥ x) i = 0 := by
  rw [isMinOn_iff]
  constructor
  · intro hmin
    obtain ⟨z, y, w, hy, hstat, hval⟩ := hQ.exists_quadraticProgram_dual_of_primal_lower_bound
      ⟨x, hA, hE⟩ fun x' hA' hE' ↦ hmin x' ⟨hA', hE'⟩
    obtain ⟨hxz, hslack⟩ := (hQ.quadraticProgram_primal_eq_dual_iff hA hE hy hstat).1
      (hval.antisymm (hQ.quadraticProgram_dual_le_primal hA hE hy hstat))
    exact ⟨y, w, hy, by rwa [hxz], hslack⟩
  · rintro ⟨y, w, hy, hstat, hslack⟩ x' ⟨hA', hE'⟩
    rw [(hQ.quadraticProgram_primal_eq_dual_iff hA hE hy hstat).2 ⟨rfl, hslack⟩]
    exact hQ.quadraticProgram_dual_le_primal hA' hE' hy hstat

end PosSemidef

end Matrix
