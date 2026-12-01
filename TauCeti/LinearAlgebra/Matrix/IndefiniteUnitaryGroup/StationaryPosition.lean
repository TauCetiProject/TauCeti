/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Position
public import Mathlib.Analysis.Complex.Basic
import TauCeti.LinearAlgebra.Lagrange

/-!
# Existence of the stationary position

Let `a 0 > a 1 > ⋯ > a (L - 1)` and `b 0 < b 1 < ⋯ < b (L' - 1)` be reals with every `a i` below
every `b j`, and `L = L' + 2 d + 1`. On `ℂ ^ (X ⊕ Fin L)` take the diagonal form whose entries are
arbitrary nonzero complex numbers on the common coordinates `X` and the alternating signs
`+, -, +, …` on `Fin L`, and the diagonal real weight that is `a` on `Fin L`; on `ℂ ^ (X ⊕ Fin L')`
take the same entries of the form and the same weights on `X`, and the alternating signs and the
weight `b` on `Fin L'`. The forms are Hermitian when their entries on `X` are real, as for the
signs of the unitary groups. Then there is a stationary position (`TauCeti.IsStationaryPosition`)
with `d + 1` vectors: the weight moves `v_j` to `v_{j+1}` for `j ≤ d`, the isometry `i₀` is the
identity on `X`, it compresses the weight on `n` to the weight on `m`, and
`⟨v_{d+1}, v_{d+1}⟩ = (-1) ^ L'` (`TauCeti.exists_isStationaryPosition`). If the weights `a i` are
pairwise separated by at least `1`, and so are the `b j`, and they lie in `[-3 B, -B]` and in
`[0, B']` with `1 ≤ B` and `0 ≤ B'`, the entries of `v`, of `i₀` and of the vectors `μ ^ c v₁` for
`c ≤ 2 d` have modulus at most `(3 B + B') ^ L`
(`TauCeti.exists_isStationaryPosition_and_norm_le`).

The construction realises the weight on `Fin L` as multiplication by `t` on the real polynomials
modulo `p = ∏ (t - a i)`, through their values at the roots `a i`, and the alternating form as a
sum of residues. With `q = ∏ (t - b j)`, the vector `[F]` of a real polynomial `F` has the
coordinates `F (a i) / √|p' (a i) q (a i)|`, and as the signs of `p' (a i)` alternate while those
of `q (a i)` do not, for real polynomials `F` and `G`
`⟨[F], [G]⟩ = (-1) ^ L' ∑ i, F (a i) G (a i) / (p' (a i) q (a i))`. The vectors are
`v_{c+1} = [t ^ c q]` and the columns of `i₀` off `X` are the normalised vectors
`σ_j [q / (t - b j)]`; the residue sums `∑ i, F (a i) / p' (a i) = F.coeff (L - 1)` for
`deg F < L` (`Lagrange.coeff_eq_sum`) and
`Lagrange.sum_eval_nodal_erase_mul_div_eval_derivative_mul_eval_nodal` give all the products.

For the unitary groups of diagonal matrices of signs, with the weights of the lowest `K`-types of
two discrete series with a large gap, this position is an input to the lower bound for the twisted
paired period under the hypotheses of §8.6 of the roadmap.

## Main results

* `TauCeti.exists_isStationaryPosition`: the stationary position exists.
* `TauCeti.exists_isStationaryPosition_and_norm_le`: with the bounds on its entries.

## References

* H. He, *On the Gan–Gross–Prasad conjecture for `U(p, q)`*, Invent. Math. 209 (2017), 837–884.
* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0): the construction, the residue computations and the bounds follow
  `New.DiscreteSeries.IsSteep.exists_isStationary` and the lemmas about `polyVec`,
  `isometryScale`, `positionVec` and `positionIsometry` in
  `src/New/Appendix/DiscreteSeries/StationaryPosition.lean`; here the weights are real, the
  forms on the common coordinates are arbitrary nonzero complex scalars, and in the bounds the
  separation of the weights by at least `1` replaces their integrality.
-/

public section

noncomputable section

open Finset Polynomial Lagrange

namespace TauCeti

/-! ### Values of polynomials at the roots of `p` -/

section Real

variable {L L' : ℕ} {a : Fin L → ℝ} {b : Fin L' → ℝ}

/-- The normalising factor `√|p' (a i) q (a i)|` of the coordinate at `i`, where `p` and `q` are
the monic polynomials with the roots `a i` and `b j`. -/
private def stationaryScale (a : Fin L → ℝ) (b : Fin L' → ℝ) (i : Fin L) : ℝ :=
  √|(derivative (nodal univ a)).eval (a i) * (nodal univ b).eval (a i)|

/-- The coordinate at `i` of the vector `[t ^ c q]`. -/
private def stationaryFlagCoord (a : Fin L → ℝ) (b : Fin L' → ℝ) (c : ℕ) (i : Fin L) : ℝ :=
  a i ^ c * (nodal univ b).eval (a i) / stationaryScale a b i

/-- The factor `√|p (b j) / q' (b j)|` that normalises the vector `[q / (t - b j)]`. -/
private def stationaryIsoScale (a : Fin L → ℝ) (b : Fin L' → ℝ) (j : Fin L') : ℝ :=
  √|(nodal univ a).eval (b j) / (derivative (nodal univ b)).eval (b j)|

/-- The coordinate at `i` of the normalised vector `[q / (t - b j)]`. -/
private def stationaryIsoCoord (a : Fin L → ℝ) (b : Fin L' → ℝ) (j : Fin L') (i : Fin L) : ℝ :=
  stationaryIsoScale a b j * (nodal (univ.erase j) b).eval (a i) / stationaryScale a b i

private theorem stationaryScale_pos (ha : StrictAnti a) (hab : ∀ i j, a i < b j) (i : Fin L) :
    0 < stationaryScale a b i := by
  rw [stationaryScale]
  exact Real.sqrt_pos.2 (abs_pos.2 (mul_ne_zero
    (eval_derivative_nodal_ne_zero (mem_univ i) fun _ _ hji ↦ ha.injective.ne hji.symm)
    (eval_nodal_not_at_node fun k _ ↦ (hab i k).ne)))

/-- The alternating form of two vectors with the coordinates `f i / √|p' (a i) q (a i)|` and
`g i / √|p' (a i) q (a i)|` is the sum of residues
`(-1) ^ L' ∑ i, f i g i / (p' (a i) q (a i))`. -/
private theorem sum_neg_one_pow_mul_div_stationaryScale (ha : StrictAnti a)
    (hab : ∀ i j, a i < b j) (f g : Fin L → ℝ) :
    ∑ i : Fin L, (-1) ^ (i : ℕ) * (f i / stationaryScale a b i * (g i / stationaryScale a b i)) =
      (-1) ^ L' * ∑ i, f i * g i /
        ((derivative (nodal univ a)).eval (a i) * (nodal univ b).eval (a i)) := by
  rw [mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  have hs : stationaryScale a b i ^ 2 =
      (-1) ^ (i : ℕ) * (derivative (nodal univ a)).eval (a i) *
        ((-1) ^ L' * (nodal univ b).eval (a i)) := by
    rw [stationaryScale, Real.sq_sqrt (abs_nonneg _),
      abs_eval_derivative_nodal_mul_eval_nodal_of_antitone ha.antitone fun j _ ↦ (hab i j).le,
      card_univ, Fintype.card_fin]
  have hp := eval_derivative_nodal_ne_zero (mem_univ i) fun _ _ hji ↦ ha.injective.ne hji.symm
  have hq : (nodal univ b).eval (a i) ≠ 0 := eval_nodal_not_at_node fun k _ ↦ (hab i k).ne
  have hs0 := (stationaryScale_pos ha hab i).ne'
  have h2 : ((-1 : ℝ) ^ L') ^ 2 = 1 := by rw [← pow_mul, pow_mul', neg_one_sq, one_pow]
  field_simp
  rw [hs]
  linear_combination (-((-1) ^ (i : ℕ) * f i * g i * (derivative (nodal univ a)).eval (a i) *
    (nodal univ b).eval (a i))) * h2

/-- The residue sum of the numerator `q (a i) F (a i)` for `deg F < L` is the coefficient of
`t ^ (L - 1)` in `F` (`Lagrange.coeff_eq_sum`), as `q (a i)` cancels. -/
private theorem sum_eval_nodal_mul_div_eq_coeff (ha : Function.Injective a)
    (hab : ∀ i j, a i ≠ b j) {F : ℝ[X]} (hF : F.natDegree < L) :
    ∑ i, (nodal univ b).eval (a i) * F.eval (a i) /
        ((derivative (nodal univ a)).eval (a i) * (nodal univ b).eval (a i)) =
      F.coeff (L - 1) := by
  have hdeg : F.degree < ((#(univ : Finset (Fin L)) : ℕ) : WithBot ℕ) := by
    rw [card_univ, Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast hF)
  have hcoeff := coeff_eq_sum ha.injOn hdeg
  rw [card_univ, Fintype.card_fin] at hcoeff
  rw [hcoeff]
  refine sum_congr rfl fun i _ ↦ ?_
  have hq : (nodal univ b).eval (a i) ≠ 0 := eval_nodal_not_at_node fun k _ ↦ hab i k
  rw [eval_nodal_derivative_eval_node_eq (mem_univ i), eval_nodal (s := univ.erase i)]
  field_simp

/-- **The products of the vectors `[t ^ c q]`.** For `c + c' + L' < L`,
`⟨[t ^ c q], [t ^ c' q]⟩` is `(-1) ^ L'` if `c + c' + L' + 1 = L` and `0` otherwise. -/
private theorem sum_neg_one_pow_mul_stationaryFlagCoord (ha : StrictAnti a)
    (hab : ∀ i j, a i < b j) {c c' : ℕ} (h : c + c' + L' < L) :
    ∑ i : Fin L, (-1) ^ (i : ℕ) *
        (stationaryFlagCoord a b c i * stationaryFlagCoord a b c' i) =
      if c + c' + L' + 1 = L then (-1) ^ L' else 0 := by
  have hM : (X ^ (c + c') * nodal univ b).Monic := (monic_X_pow _).mul nodal_monic
  have hdeg : (X ^ (c + c') * nodal univ b).natDegree = c + c' + L' := by
    rw [(monic_X_pow _).natDegree_mul nodal_monic, natDegree_X_pow, natDegree_nodal, card_univ,
      Fintype.card_fin]
  have hnum (i : Fin L) : a i ^ c * (nodal univ b).eval (a i) *
      (a i ^ c' * (nodal univ b).eval (a i)) =
      (nodal univ b).eval (a i) * (X ^ (c + c') * nodal univ b).eval (a i) := by
    rw [eval_mul, eval_pow, eval_X, pow_add]
    ring
  simp only [stationaryFlagCoord]
  rw [sum_neg_one_pow_mul_div_stationaryScale ha hab]
  simp only [hnum]
  rw [sum_eval_nodal_mul_div_eq_coeff ha.injective (fun i j ↦ (hab i j).ne) (by omega)]
  split_ifs with hL
  · have hcoeff : L - 1 = (X ^ (c + c') * nodal univ b).natDegree := by omega
    rw [hcoeff, hM.coeff_natDegree, mul_one]
  · have hlt : (X ^ (c + c') * nodal univ b).natDegree < L - 1 := by omega
    rw [coeff_eq_zero_of_natDegree_lt hlt, mul_zero]

/-- The vectors `[q / (t - b j)]` are orthogonal to the vectors `[t ^ c q]` for `c + L' < L`. -/
private theorem sum_neg_one_pow_mul_stationaryFlagCoord_mul_stationaryIsoCoord
    (ha : StrictAnti a) (hab : ∀ i j, a i < b j) {c : ℕ} (h : c + L' < L) (j : Fin L') :
    ∑ i : Fin L, (-1) ^ (i : ℕ) *
        (stationaryFlagCoord a b c i * stationaryIsoCoord a b j i) = 0 := by
  have hdeg : (X ^ c * nodal (univ.erase j) b).natDegree + 1 < L := by
    have := natDegree_mul_le (p := (X : ℝ[X]) ^ c) (q := nodal (univ.erase j) b)
    rw [natDegree_X_pow, natDegree_nodal, card_erase_of_mem (mem_univ j), card_univ,
      Fintype.card_fin] at this
    have := j.pos
    omega
  have hlt : (X ^ c * nodal (univ.erase j) b).natDegree < L - 1 := by omega
  have hterm (i : Fin L) : a i ^ c * (nodal univ b).eval (a i) *
      (stationaryIsoScale a b j * (nodal (univ.erase j) b).eval (a i)) /
        ((derivative (nodal univ a)).eval (a i) * (nodal univ b).eval (a i)) =
      stationaryIsoScale a b j *
        ((nodal univ b).eval (a i) * (X ^ c * nodal (univ.erase j) b).eval (a i) /
          ((derivative (nodal univ a)).eval (a i) * (nodal univ b).eval (a i))) := by
    rw [eval_mul, eval_pow, eval_X]
    ring
  simp only [stationaryFlagCoord, stationaryIsoCoord]
  rw [sum_neg_one_pow_mul_div_stationaryScale ha hab]
  simp only [hterm]
  rw [← mul_sum, sum_eval_nodal_mul_div_eq_coeff ha.injective (fun i j ↦ (hab i j).ne) (by omega),
    coeff_eq_zero_of_natDegree_lt hlt, mul_zero, mul_zero]

/-- **The products of the vectors `[q / (t - b j)]`.** Normalised, they are orthogonal, and
`⟨·, ·⟩` takes the value `(-1) ^ j` on the `j`th. -/
private theorem sum_neg_one_pow_mul_stationaryIsoCoord (ha : StrictAnti a) (hb : StrictMono b)
    (hab : ∀ i j, a i < b j) (hL : L' ≤ L) (j k : Fin L') :
    ∑ i : Fin L, (-1) ^ (i : ℕ) *
        (stationaryIsoCoord a b j i * stationaryIsoCoord a b k i) =
      if j = k then (-1) ^ (j : ℕ) else 0 := by
  have hdeg : (nodal (univ.erase k) b).degree <
      ((#(univ : Finset (Fin L)) : ℕ) : WithBot ℕ) := by
    have hlt : #((univ : Finset (Fin L')).erase k) < L := by
      have := k.is_lt
      rw [card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin]
      omega
    rw [degree_nodal, card_univ, Fintype.card_fin]
    exact_mod_cast hlt
  have hsum := sum_eval_nodal_erase_mul_div_eval_derivative_mul_eval_nodal ha.injective.injOn
    (fun i _ k _ ↦ (hab i k).ne) (mem_univ j) hdeg
  simp only [stationaryIsoCoord]
  have hfactor : ∑ i, stationaryIsoScale a b j * (nodal (univ.erase j) b).eval (a i) *
      (stationaryIsoScale a b k * (nodal (univ.erase k) b).eval (a i)) /
      ((derivative (nodal univ a)).eval (a i) * (nodal univ b).eval (a i)) =
      stationaryIsoScale a b j * stationaryIsoScale a b k *
        ∑ i, (nodal (univ.erase j) b).eval (a i) * (nodal (univ.erase k) b).eval (a i) /
          ((derivative (nodal univ a)).eval (a i) * (nodal univ b).eval (a i)) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [sum_neg_one_pow_mul_div_stationaryScale ha hab, hfactor, hsum]
  split_ifs with hjk
  · subst hjk
    -- On the diagonal: `σ_j ^ 2 = p (b j) / ((-1) ^ (L' - 1 - j) q' (b j))`.
    have hP := eval_nodal_pos_of_forall_lt (s := univ) (v := a) (c := b j) fun i _ ↦ hab i j
    have hσ : stationaryIsoScale a b j * stationaryIsoScale a b j =
        (nodal univ a).eval (b j) /
          ((-1) ^ (L' - 1 - (j : ℕ)) * (derivative (nodal univ b)).eval (b j)) := by
      rw [stationaryIsoScale, Real.mul_self_sqrt (abs_nonneg _), abs_div, abs_of_pos hP,
        abs_eval_derivative_nodal_of_monotone hb.monotone j]
    have hexp : L' + 1 = (j : ℕ) + (L' - 1 - j) + 2 := by omega
    have he : (-1 : ℝ) ^ (L' + 1) = (-1) ^ (j : ℕ) * (-1) ^ (L' - 1 - (j : ℕ)) := by
      rw [← pow_add, hexp, pow_add, neg_one_sq, mul_one]
    rw [hσ, ← eval_nodal_derivative_eval_node_eq (mem_univ j)]
    have := eval_derivative_nodal_ne_zero (mem_univ j) fun _ _ hkj ↦ hb.injective.ne hkj.symm
    have := hP.ne'
    field_simp
    rw [mul_comm, ← he, pow_succ, mul_neg_one]
  · rw [eval_nodal_at_node (mem_erase.2 ⟨hjk, mem_univ j⟩)]
    simp

/-- Multiplication by `t`: `a i [t ^ c q]_i = [t ^ (c + 1) q]_i`. -/
private theorem mul_stationaryFlagCoord (c : ℕ) (i : Fin L) :
    a i * stationaryFlagCoord a b c i = stationaryFlagCoord a b (c + 1) i := by
  simp only [stationaryFlagCoord, pow_succ]
  ring

/-- Multiplication by `t ^ c`: `a i ^ c [q]_i = [t ^ c q]_i`. -/
private theorem pow_mul_stationaryFlagCoord_zero (c : ℕ) (i : Fin L) :
    a i ^ c * stationaryFlagCoord a b 0 i = stationaryFlagCoord a b c i := by
  simp only [stationaryFlagCoord, pow_zero, one_mul]
  ring

/-- Multiplication by `t - b j` sends the normalised vector `σ_j [q / (t - b j)]`, the `j`-th
column of `i₀` off `X`, to `σ_j [q] = σ_j v₁`. -/
private theorem sub_mul_stationaryIsoCoord (j : Fin L') (i : Fin L) :
    (a i - b j) * stationaryIsoCoord a b j i =
      stationaryIsoScale a b j * stationaryFlagCoord a b 0 i := by
  simp only [stationaryIsoCoord, stationaryFlagCoord, pow_zero, one_mul]
  rw [eval_nodal_eq_mul_eval_nodal_erase (v := b) (mem_univ j)]
  ring

/-! ### Bounds for the coordinates -/

section Bounds

variable {B B' : ℝ}

/-- For weights `a i ≤ -B` and `0 ≤ b j` with `1 ≤ B`, `1 ≤ |a i - b j|`. -/
private theorem one_le_abs_sub_of_le (hB : 1 ≤ B) (ha : ∀ i, a i ≤ -B) (hb : ∀ j, 0 ≤ b j)
    (i : Fin L) (j : Fin L') : 1 ≤ |a i - b j| := by
  rw [abs_sub_comm, abs_of_pos (by linarith [ha i, hb j])]
  linarith [ha i, hb j]

/-- For weights `a i ∈ [-3 B, -B]` and `b j ∈ [0, B']`, `|a i - b j| ≤ 3 B + B'`. -/
private theorem abs_sub_le_of_mem_Icc (haI : ∀ i, a i ∈ Set.Icc (-3 * B) (-B))
    (hbI : ∀ j, b j ∈ Set.Icc 0 B') (i : Fin L) (j : Fin L') : |a i - b j| ≤ 3 * B + B' := by
  obtain ⟨ha₁, ha₂⟩ := haI i
  obtain ⟨hb₁, hb₂⟩ := hbI j
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  linarith

/-- Under the same bounds, `1 ≤ |q (a i)|`. -/
private theorem one_le_abs_eval_nodal_of_le (hB : 1 ≤ B) (ha : ∀ i, a i ≤ -B)
    (hb : ∀ j, 0 ≤ b j) (i : Fin L) : 1 ≤ |(nodal univ b).eval (a i)| := by
  simpa only [one_pow] using pow_card_le_abs_eval_nodal (s := univ) (v := b) (c := a i)
    zero_le_one fun j _ ↦ one_le_abs_sub_of_le hB ha hb i j

/-- Under the same bounds, `|q (a i)| ≤ (3 B + B') ^ L'`. -/
private theorem abs_eval_nodal_le_pow (haI : ∀ i, a i ∈ Set.Icc (-3 * B) (-B))
    (hbI : ∀ j, b j ∈ Set.Icc 0 B') (i : Fin L) :
    |(nodal univ b).eval (a i)| ≤ (3 * B + B') ^ L' := by
  have h := abs_eval_nodal_le (s := univ) (v := b) (c := a i) fun j _ ↦
    abs_sub_le_of_mem_Icc haI hbI i j
  rwa [card_univ, Fintype.card_fin] at h

/-- With the weights `a i` separated by at least `1`, `|p' (a i)| ≥ 1`, so
`√|q (a i)| ≤ √|p' (a i) q (a i)|`. -/
private theorem sqrt_abs_eval_nodal_le_stationaryScale
    (hag : Pairwise fun i i' ↦ 1 ≤ |a i - a i'|) (i : Fin L) :
    √|(nodal univ b).eval (a i)| ≤ stationaryScale a b i := by
  have hP : 1 ≤ |(derivative (nodal univ a)).eval (a i)| := by
    simpa only [one_pow] using pow_card_sub_one_le_abs_eval_derivative_nodal zero_le_one
      (mem_univ i) fun j _ hji ↦ hag hji.symm
  rw [stationaryScale, abs_mul]
  exact Real.sqrt_le_sqrt (le_mul_of_one_le_left (abs_nonneg _) hP)

private theorem abs_stationaryFlagCoord_le (hB : 1 ≤ B) (hB' : 0 ≤ B')
    (haI : ∀ i, a i ∈ Set.Icc (-3 * B) (-B)) (hbI : ∀ j, b j ∈ Set.Icc 0 B')
    (hag : Pairwise fun i i' ↦ 1 ≤ |a i - a i'|) (c : ℕ) (i : Fin L) :
    |stationaryFlagCoord a b c i| ≤ (3 * B + B') ^ (c + L') := by
  have haB : ∀ i, a i ≤ -B := fun i ↦ (haI i).2
  have hb0 : ∀ j, 0 ≤ b j := fun j ↦ (hbI j).1
  have hs1 : 1 ≤ stationaryScale a b i :=
    (Real.one_le_sqrt.2 (one_le_abs_eval_nodal_of_le hB haB hb0 i)).trans
      (sqrt_abs_eval_nodal_le_stationaryScale hag i)
  have ha : |a i| ≤ 3 * B + B' := by
    obtain ⟨ha₁, ha₂⟩ := haI i
    rw [abs_of_neg (by linarith)]
    linarith
  rw [stationaryFlagCoord, abs_div, abs_of_pos (zero_lt_one.trans_le hs1), abs_mul, abs_pow,
    pow_add]
  refine (div_le_self (by positivity) hs1).trans ?_
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha c) (abs_eval_nodal_le_pow haI hbI i)
    (abs_nonneg _) (by positivity)

private theorem abs_stationaryIsoCoord_le (hB : 1 ≤ B)
    (haI : ∀ i, a i ∈ Set.Icc (-3 * B) (-B)) (hbI : ∀ j, b j ∈ Set.Icc 0 B')
    (hag : Pairwise fun i i' ↦ 1 ≤ |a i - a i'|) (hbg : Pairwise fun j j' ↦ 1 ≤ |b j - b j'|)
    (hL : L' ≤ L + 1) (j : Fin L') (i : Fin L) :
    |stationaryIsoCoord a b j i| ≤ (3 * B + B') ^ L := by
  have hB' : 0 ≤ B' := (hbI j).1.trans (hbI j).2
  have haB : ∀ i, a i ≤ -B := fun i ↦ (haI i).2
  have hb0 : ∀ j, 0 ≤ b j := fun j ↦ (hbI j).1
  set D := 3 * B + B'
  have hD : 1 ≤ D := by linarith
  have hQ := one_le_abs_eval_nodal_of_le hB haB hb0 i
  have hs := sqrt_abs_eval_nodal_le_stationaryScale (b := b) hag i
  have hs0 : 0 < stationaryScale a b i := (Real.sqrt_pos.2 (by linarith)).trans_le hs
  -- `σ_j ≤ √(D ^ L)`, as `|q' (b j)| ≥ 1` and `|p (b j)| ≤ D ^ L`.
  have hσ : stationaryIsoScale a b j ≤ √(D ^ L) := by
    have hQ' : 1 ≤ |(derivative (nodal univ b)).eval (b j)| := by
      simpa only [one_pow] using pow_card_sub_one_le_abs_eval_derivative_nodal zero_le_one
        (mem_univ j) fun k _ hkj ↦ hbg hkj.symm
    have hP : |(nodal univ a).eval (b j)| ≤ D ^ L := by
      have := abs_eval_nodal_le (s := univ) (v := a) (c := b j) (D := D) fun k _ ↦ by
        rw [abs_sub_comm]; exact abs_sub_le_of_mem_Icc haI hbI k j
      rwa [card_univ, Fintype.card_fin] at this
    rw [stationaryIsoScale, abs_div]
    exact Real.sqrt_le_sqrt ((div_le_self (abs_nonneg _) hQ').trans hP)
  -- `|q_j (a i)| / s_i ≤ √|q_j (a i)| ≤ √(D ^ L)`, as `q (a i) = (a i - b j) q_j (a i)` with
  -- `|a i - b j| ≥ 1`, and `1 ≤ |q_j (a i)| ≤ D ^ (L' - 1)`.
  have hG : |(nodal (univ.erase j) b).eval (a i)| / stationaryScale a b i ≤ √(D ^ L) := by
    have hq : |(nodal univ b).eval (a i)| =
        |a i - b j| * |(nodal (univ.erase j) b).eval (a i)| := by
      rw [eval_nodal_eq_mul_eval_nodal_erase (mem_univ j), abs_mul]
    have hGQ : |(nodal (univ.erase j) b).eval (a i)| ≤ |(nodal univ b).eval (a i)| := by
      rw [hq]
      exact le_mul_of_one_le_left (abs_nonneg _) (one_le_abs_sub_of_le hB haB hb0 i j)
    have hG1 : 1 ≤ |(nodal (univ.erase j) b).eval (a i)| := by
      simpa only [one_pow] using pow_card_le_abs_eval_nodal (s := univ.erase j) (v := b)
        (c := a i) zero_le_one fun k _ ↦ one_le_abs_sub_of_le hB haB hb0 i k
    have hGD : |(nodal (univ.erase j) b).eval (a i)| ≤ D ^ L := by
      have hcard : #((univ : Finset (Fin L')).erase j) ≤ L := by
        rw [card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]
        omega
      exact (abs_eval_nodal_le fun k _ ↦ abs_sub_le_of_mem_Icc haI hbI i k).trans
        (pow_le_pow_right₀ hD hcard)
    calc |(nodal (univ.erase j) b).eval (a i)| / stationaryScale a b i
        ≤ |(nodal (univ.erase j) b).eval (a i)| / √|(nodal (univ.erase j) b).eval (a i)| :=
          div_le_div_of_nonneg_left (abs_nonneg _) (Real.sqrt_pos.2 (by linarith))
            ((Real.sqrt_le_sqrt hGQ).trans hs)
      _ = √|(nodal (univ.erase j) b).eval (a i)| := Real.div_sqrt
      _ ≤ √(D ^ L) := Real.sqrt_le_sqrt hGD
  rw [stationaryIsoCoord, mul_div_assoc, abs_mul, abs_div, abs_of_pos hs0, stationaryIsoScale,
    abs_of_nonneg (Real.sqrt_nonneg _), ← Real.mul_self_sqrt (by positivity : 0 ≤ D ^ L),
    ← stationaryIsoScale]
  exact mul_le_mul hσ hG (by positivity) (Real.sqrt_nonneg _)

end Bounds

end Real

/-! ### The matrices of the position -/

section Matrices

open _root_.Matrix

variable {n m X : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
  [DecidableEq X] {L L' d : ℕ} {e : X ⊕ Fin L ≃ n} {e' : X ⊕ Fin L' ≃ m}
  {a : Fin L → ℝ} {b : Fin L' → ℝ}

/-- The matrix whose columns are the vectors `v_{c+1} = [t ^ c q]`, `c ≤ d`, on the coordinates
`Fin L`, and which vanishes on `X`. -/
private def stationaryVec (e : X ⊕ Fin L ≃ n) (a : Fin L → ℝ) (b : Fin L' → ℝ) (d : ℕ) :
    Matrix n (Fin (d + 1)) ℂ :=
  reindex e (Equiv.refl _) (fromRows 0 (of fun i c ↦ (stationaryFlagCoord a b c i : ℂ)))

/-- The isometry `i₀`: the identity on `X`, and the normalised vectors `σ_j [q / (t - b j)]` on
the coordinates `Fin L'`. -/
private def stationaryIso (e : X ⊕ Fin L ≃ n) (e' : X ⊕ Fin L' ≃ m) (a : Fin L → ℝ)
    (b : Fin L' → ℝ) : Matrix n m ℂ :=
  reindex e e' (fromBlocks (1 : Matrix X X ℂ) 0 0 (of fun i j ↦ (stationaryIsoCoord a b j i : ℂ)))

omit [Fintype n] [DecidableEq n] [DecidableEq X] in
@[simp] private theorem stationaryVec_inl (x : X) (c : Fin (d + 1)) :
    stationaryVec e a b d (e (.inl x)) c = 0 := by
  simp [stationaryVec]

omit [Fintype n] [DecidableEq n] [DecidableEq X] in
@[simp] private theorem stationaryVec_inr (i : Fin L) (c : Fin (d + 1)) :
    stationaryVec e a b d (e (.inr i)) c = stationaryFlagCoord a b c i := by
  simp [stationaryVec]

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
@[simp] private theorem stationaryIso_inl_inl (x y : X) :
    stationaryIso e e' a b (e (.inl x)) (e' (.inl y)) = if x = y then 1 else 0 := by
  simp only [stationaryIso, reindex_apply, submatrix_apply, Equiv.symm_apply_apply,
    fromBlocks_apply₁₁, Matrix.one_apply]

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
@[simp] private theorem stationaryIso_inl_inr (x : X) (j : Fin L') :
    stationaryIso e e' a b (e (.inl x)) (e' (.inr j)) = 0 := by
  simp [stationaryIso]

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
@[simp] private theorem stationaryIso_inr_inl (i : Fin L) (y : X) :
    stationaryIso e e' a b (e (.inr i)) (e' (.inl y)) = 0 := by
  simp [stationaryIso]

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
@[simp] private theorem stationaryIso_inr_inr (i : Fin L) (j : Fin L') :
    stationaryIso e e' a b (e (.inr i)) (e' (.inr j)) = stationaryIsoCoord a b j i := by
  simp [stationaryIso]

omit [DecidableEq n] [DecidableEq X] in
/-- Reindexing the rows along `e` carries the form of `diagonal ε` to that of
`diagonal (ε ∘ e)`. -/
private theorem conjTranspose_reindex_mul_diagonal_mul_reindex {k p q p' q' : Type*}
    [Fintype k] [DecidableEq k] [DecidableEq n] (e : k ≃ n) (f : p ≃ p') (g : q ≃ q')
    (A : Matrix k p ℂ) (B : Matrix k q ℂ) (ε : n → ℂ) :
    (reindex e f A)ᴴ * diagonal ε * reindex e g B = reindex f g (Aᴴ * diagonal (ε ∘ e) * B) := by
  have hd : diagonal ε = (diagonal (ε ∘ e)).submatrix e.symm e.symm := by
    rw [submatrix_diagonal_equiv, Function.comp_assoc, e.self_comp_symm, Function.comp_id]
  rw [hd]
  simp only [reindex_apply, conjTranspose_submatrix, submatrix_mul_equiv]

omit [Fintype n] [DecidableEq n] in
/-- In the coordinates `X ⊕ Fin L`, the form `diagonal ε` is block diagonal, with the alternating
signs on `Fin L`. -/
private theorem diagonal_comp_eq_fromBlocks {ε : n → ℂ}
    (hε : ∀ i : Fin L, ε (e (.inr i)) = (-1) ^ (i : ℕ)) :
    diagonal (ε ∘ e) = fromBlocks (diagonal fun x ↦ ε (e (.inl x))) 0 0
      (diagonal fun i : Fin L ↦ (-1 : ℂ) ^ (i : ℕ)) := by
  rw [fromBlocks_diagonal]
  congr 1
  funext k
  rcases k with x | i
  · rfl
  · exact hε i

/-- An entry of `Fᴴ * diagonal ((-1) ^ i) * G` for real matrices `F` and `G` with rows `Fin L` is
the alternating sum of the products of their entries. -/
private theorem conjTranspose_mul_diagonal_neg_one_pow_mul_apply {p q : Type*}
    (f : Fin L → p → ℝ) (g : Fin L → q → ℝ) (r : p) (r' : q) :
    ((of fun i r ↦ (f i r : ℂ) : Matrix (Fin L) p ℂ)ᴴ *
        diagonal (fun i : Fin L ↦ (-1 : ℂ) ^ (i : ℕ)) *
        (of fun i r' ↦ (g i r' : ℂ) : Matrix (Fin L) q ℂ)) r r' =
      ((∑ i : Fin L, (-1 : ℝ) ^ (i : ℕ) * (f i r * g i r') : ℝ) : ℂ) := by
  rw [Matrix.mul_apply]
  simp only [mul_diagonal, conjTranspose_apply, of_apply, Complex.star_def, Complex.conj_ofReal]
  push_cast
  exact sum_congr rfl fun i _ ↦ by ring

omit [DecidableEq X] in
/-- The entries of the Gram matrix `vᴴ J v` are the alternating forms of the coordinates. -/
private theorem stationaryVec_gram_apply {ε : n → ℂ}
    (hε : ∀ i : Fin L, ε (e (.inr i)) = (-1) ^ (i : ℕ)) (c c' : Fin (d + 1)) :
    ((stationaryVec e a b d)ᴴ * diagonal ε * stationaryVec e a b d) c c' =
      ((∑ i : Fin L, (-1) ^ (i : ℕ) *
        (stationaryFlagCoord a b c i * stationaryFlagCoord a b c' i) : ℝ) : ℂ) := by
  classical
  have := @Finite.sum_left X (Fin L) (Finite.of_equiv n e.symm)
  have := Fintype.ofFinite X
  rw [stationaryVec, conjTranspose_reindex_mul_diagonal_mul_reindex, diagonal_comp_eq_fromBlocks hε,
    conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks,
    fromCols_mul_fromRows]
  simp only [conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero,
    reindex_apply, Equiv.refl_symm, submatrix_apply, Equiv.refl_apply]
  exact conjTranspose_mul_diagonal_neg_one_pow_mul_apply _ _ c c'

omit [DecidableEq X] in
/-- The Gram matrix of the vectors `v_{c+1}`: `⟨v_{c+1}, v_{c'+1}⟩` is `(-1) ^ L'` if
`c + c' = 2 d` and `0` otherwise. -/
private theorem stationaryVec_gram_apply_eq_ite {ε : n → ℂ} (hL : L = L' + 2 * d + 1)
    (ha : StrictAnti a) (hab : ∀ i j, a i < b j)
    (hε : ∀ i : Fin L, ε (e (.inr i)) = (-1) ^ (i : ℕ)) (c c' : Fin (d + 1)) :
    ((stationaryVec e a b d)ᴴ * diagonal ε * stationaryVec e a b d) c c' =
      if (c : ℕ) + c' = 2 * d then (-1) ^ L' else 0 := by
  have hc := c.is_lt
  have hc' := c'.is_lt
  have hlt : (c : ℕ) + c' + L' < L := by omega
  have hiff : (c : ℕ) + c' + L' + 1 = L ↔ (c : ℕ) + c' = 2 * d := by omega
  rw [stationaryVec_gram_apply hε, sum_neg_one_pow_mul_stationaryFlagCoord ha hab hlt]
  simp only [hiff]
  split_ifs <;> push_cast <;> rfl

omit [Fintype m] in
/-- The isometry `i₀` carries the form of `η` to the form of `ε`. -/
private theorem stationaryIso_gram {ε : n → ℂ} {η : m → ℂ} (hL : L' ≤ L) (ha : StrictAnti a)
    (hb : StrictMono b) (hab : ∀ i j, a i < b j) (hεX : ∀ x, ε (e (.inl x)) = η (e' (.inl x)))
    (hε : ∀ i : Fin L, ε (e (.inr i)) = (-1) ^ (i : ℕ))
    (hη : ∀ j : Fin L', η (e' (.inr j)) = (-1) ^ (j : ℕ)) :
    (stationaryIso e e' a b)ᴴ * diagonal ε * stationaryIso e e' a b = diagonal η := by
  have := @Finite.sum_left X (Fin L) (Finite.of_equiv n e.symm)
  have := Fintype.ofFinite X
  have hη' : diagonal η = reindex e' e' (fromBlocks (diagonal fun x ↦ η (e' (.inl x))) 0 0
      (diagonal fun j : Fin L' ↦ (-1 : ℂ) ^ (j : ℕ))) := by
    rw [fromBlocks_diagonal, reindex_apply, submatrix_diagonal_equiv]
    congr 1
    funext l
    obtain ⟨l, rfl⟩ := e'.surjective l
    rcases l with y | j
    · simp
    · simp [hη]
  rw [stationaryIso, conjTranspose_reindex_mul_diagonal_mul_reindex, diagonal_comp_eq_fromBlocks hε,
    hη', fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
  simp only [conjTranspose_one, conjTranspose_zero, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, hεX]
  congr 2
  ext j k
  rw [conjTranspose_mul_diagonal_neg_one_pow_mul_apply, sum_neg_one_pow_mul_stationaryIsoCoord
    ha hb hab hL j k, diagonal_apply]
  split_ifs <;> simp

omit [Fintype m] [DecidableEq m] in
/-- The image of `i₀` is orthogonal to the vectors `v_j`. -/
private theorem stationaryIso_orthogonal {ε : n → ℂ} (hL : L = L' + 2 * d + 1)
    (ha : StrictAnti a) (hab : ∀ i j, a i < b j)
    (hε : ∀ i : Fin L, ε (e (.inr i)) = (-1) ^ (i : ℕ)) :
    (stationaryIso e e' a b)ᴴ * diagonal ε * stationaryVec e a b d = 0 := by
  have := @Finite.sum_left X (Fin L) (Finite.of_equiv n e.symm)
  have := Fintype.ofFinite X
  rw [stationaryIso, stationaryVec, conjTranspose_reindex_mul_diagonal_mul_reindex,
    diagonal_comp_eq_fromBlocks hε, fromBlocks_conjTranspose, fromBlocks_multiply,
    fromBlocks_mul_fromRows]
  simp only [conjTranspose_one, conjTranspose_zero, Matrix.one_mul, Matrix.zero_mul,
    Matrix.mul_zero, zero_add, add_zero]
  have h0 : (of fun i j ↦ (stationaryIsoCoord a b j i : ℂ))ᴴ *
      diagonal (fun i : Fin L ↦ (-1 : ℂ) ^ (i : ℕ)) *
        of (fun i c ↦ (stationaryFlagCoord a b c i : ℂ) : Fin L → Fin (d + 1) → ℂ) = 0 := by
    ext j c
    rw [conjTranspose_mul_diagonal_neg_one_pow_mul_apply, Matrix.zero_apply]
    have hc : (c : ℕ) + L' < L := by omega
    simp only [mul_comm (stationaryIsoCoord a b j _)]
    rw [sum_neg_one_pow_mul_stationaryFlagCoord_mul_stationaryIsoCoord ha hab hc j,
      Complex.ofReal_zero]
  rw [h0, fromRows_zero, reindex_apply, submatrix_zero, Pi.zero_def]
  rfl

omit [Fintype n] [DecidableEq n] [DecidableEq X] in
/-- The vectors `v_{c+1} = [t ^ c q]`, `c ≤ d < L`, are independent. -/
private theorem linearIndependent_stationaryVec (hd : d < L) (ha : StrictAnti a)
    (hab : ∀ i j, a i < b j) : LinearIndependent ℂ (stationaryVec e a b d).col := by
  refine Fintype.linearIndependent_iff.2 fun g hg ↦ ?_
  -- On the first `d + 1` coordinates of `Fin L`, `∑ c, g c a_i ^ c` vanishes: a Vandermonde system.
  have hinj : Function.Injective fun r : Fin (d + 1) ↦ (a (Fin.castLE hd r) : ℂ) :=
    fun r r' h ↦ Fin.castLE_injective hd (ha.injective (Complex.ofReal_injective h))
  suffices h : g = 0 from fun c ↦ congrFun h c
  refine eq_zero_of_forall_index_sum_mul_pow_eq_zero hinj fun r ↦ ?_
  set i := Fin.castLE hd r
  have hi := congrFun hg (e (.inr i))
  simp only [Finset.sum_apply, Pi.smul_apply, col_apply, stationaryVec_inr, smul_eq_mul,
    Pi.zero_apply, stationaryFlagCoord, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_pow] at hi
  have hq : (((nodal univ b).eval (a i) : ℝ) : ℂ) / (stationaryScale a b i : ℂ) ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.2 (eval_nodal_not_at_node fun k _ ↦ (hab i k).ne))
      (Complex.ofReal_ne_zero.2 (stationaryScale_pos ha hab i).ne')
  rw [← mul_left_inj' hq, zero_mul, ← hi, sum_mul]
  exact sum_congr rfl fun c _ ↦ by ring

/-- `μ i₀ = i₀ μ' + v₁ σ`, where `σ` is `σ_j` at the `j`-th coordinate of `Fin L'` and vanishes
on `X`: off `X`, multiplication by `t - b j` sends the normalised `j`-th column
`σ_j [q / (t - b j)]` of `i₀` to `σ_j [q] = σ_j v₁`. -/
private theorem diagonal_mul_stationaryIso {w : n → ℝ} {w' : m → ℝ}
    (hwX : ∀ x, w (e (.inl x)) = w' (e' (.inl x))) (ha : ∀ i, w (e (.inr i)) = a i)
    (hb : ∀ j, w' (e' (.inr j)) = b j) :
    diagonal (fun k ↦ (w k : ℂ)) * stationaryIso e e' a b =
      stationaryIso e e' a b * diagonal (fun l ↦ (w' l : ℂ)) + stationaryVec e a b d *
        vecMulVec (Pi.single (0 : Fin (d + 1)) 1) fun l ↦
          Sum.elim (fun _ ↦ 0) (fun j ↦ (stationaryIsoScale a b j : ℂ)) (e'.symm l) := by
  rw [Matrix.mul_vecMulVec, mulVec_single_one]
  ext k l
  obtain ⟨k, rfl⟩ := e.surjective k
  obtain ⟨l, rfl⟩ := e'.surjective l
  rw [Matrix.add_apply, diagonal_mul, mul_diagonal, vecMulVec_apply, col_apply,
    Equiv.symm_apply_apply]
  rcases k with x | i <;> rcases l with y | j
  · simp only [stationaryIso_inl_inl, stationaryVec_inl, zero_mul, add_zero]
    split_ifs with h
    · subst h; simp [hwX]
    · simp
  · simp
  · simp
  · have h := congrArg (fun r : ℝ ↦ (r : ℂ)) (sub_mul_stationaryIsoCoord (a := a) (b := b) j i)
    push_cast at h
    simp only [stationaryIso_inr_inr, stationaryVec_inr, Sum.elim_inr, ha, hb, Fin.val_zero]
    linear_combination h

/-- **The construction is a position**, and `⟨v_{d+1}, v_{d+1}⟩ = (-1) ^ L'`. -/
private theorem isUnitaryPosition_stationaryVec {ε : n → ℂ} {η : m → ℂ}
    (hL : L = L' + 2 * d + 1) (ha : StrictAnti a) (hb : StrictMono b) (hab : ∀ i j, a i < b j)
    (hεX : ∀ x, ε (e (.inl x)) = η (e' (.inl x)))
    (hε : ∀ i : Fin L, ε (e (.inr i)) = (-1) ^ (i : ℕ))
    (hη : ∀ j : Fin L', η (e' (.inr j)) = (-1) ^ (j : ℕ)) :
    IsUnitaryPosition (diagonal ε) (diagonal η) d (stationaryVec e a b d)
        (stationaryIso e e' a b) ∧
      ((stationaryVec e a b d)ᴴ * diagonal ε * stationaryVec e a b d) (Fin.last d)
        (Fin.last d) = (-1) ^ L' := by
  have := @Finite.sum_left X (Fin L) (Finite.of_equiv n e.symm)
  have := Fintype.ofFinite X
  have hgram := stationaryVec_gram_apply_eq_ite (e := e) (d := d) hL ha hab hε
  have hlast : ((stationaryVec e a b d)ᴴ * diagonal ε * stationaryVec e a b d) (Fin.last d)
      (Fin.last d) = (-1) ^ L' := by
    simp [hgram, two_mul]
  refine ⟨{ card_eq := ?_
            linearIndependent := linearIndependent_stationaryVec (by omega) ha hab
            gram_eq_zero := fun c c' hc ↦ ?_
            gram_last := hlast ▸ neg_one_pow_eq_or ℂ L'
            isometry := stationaryIso_gram (by omega) ha hb hab hεX hε hη
            orthogonal := stationaryIso_orthogonal hL ha hab hε }, hlast⟩
  · rw [Fintype.card_congr e.symm, Fintype.card_congr e'.symm, Fintype.card_sum,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  · rw [hgram, ite_eq_right_iff]
    intro h
    have := c.is_lt
    have := c'.is_lt
    rcases hc with hc | hc <;> [have := Fin.val_ne_of_ne hc; have := Fin.val_ne_of_ne hc] <;>
      simp only [Fin.val_last] at this <;> omega

/-- **The construction is a stationary position**, and `⟨v_{d+1}, v_{d+1}⟩ = (-1) ^ L'`. -/
private theorem isStationaryPosition_stationaryVec {ε : n → ℂ} {η : m → ℂ} {w : n → ℝ}
    {w' : m → ℝ} (hL : L = L' + 2 * d + 1) (ha : StrictAnti a) (hb : StrictMono b)
    (hab : ∀ i j, a i < b j) (hεX : ∀ x, ε (e (.inl x)) = η (e' (.inl x)))
    (hηX : ∀ x, η (e' (.inl x)) ≠ 0) (hε : ∀ i : Fin L, ε (e (.inr i)) = (-1) ^ (i : ℕ))
    (hη : ∀ j : Fin L', η (e' (.inr j)) = (-1) ^ (j : ℕ))
    (hwX : ∀ x, w (e (.inl x)) = w' (e' (.inl x))) (hwa : ∀ i, w (e (.inr i)) = a i)
    (hwb : ∀ j, w' (e' (.inr j)) = b j) :
    IsStationaryPosition (diagonal ε) (diagonal η) (diagonal fun k ↦ (w k : ℂ))
        (diagonal fun l ↦ (w' l : ℂ)) (fun x ↦ e (.inl x)) (fun x ↦ e' (.inl x)) d
        (stationaryVec e a b d) (stationaryIso e e' a b) ∧
      ((stationaryVec e a b d)ᴴ * diagonal ε * stationaryVec e a b d) (Fin.last d)
        (Fin.last d) = (-1) ^ L' := by
  obtain ⟨hP, hlast⟩ := isUnitaryPosition_stationaryVec hL ha hb hab hεX hε hη
  have hJ' : IsUnit (diagonal η).det := by
    rw [det_diagonal, isUnit_iff_ne_zero, prod_ne_zero_iff]
    intro l _
    obtain ⟨l, rfl⟩ := e'.surjective l
    rcases l with y | j
    · exact hηX y
    · rw [hη]
      exact pow_ne_zero _ (by norm_num)
  refine ⟨{ hP with
    mul_submatrix_castSucc := ?_
    formAdjoint_mul_mul := ?_
    col_eq_single := ?_ }, ?_⟩
  · ext k c
    obtain ⟨k, rfl⟩ := e.surjective k
    rw [diagonal_mul]
    rcases k with x | i
    · simp
    · simp only [submatrix_apply, id_eq, stationaryVec_inr, hwa, Fin.val_castSucc, Fin.val_succ]
      exact_mod_cast mul_stationaryFlagCoord c i
  · rw [Matrix.mul_assoc, diagonal_mul_stationaryIso (d := d) hwX hwa hwb]
    simp only [Matrix.mul_add, ← Matrix.mul_assoc, hP.formAdjoint_mul_self hJ',
      hP.formAdjoint_mul_eq_zero, Matrix.one_mul, Matrix.zero_mul, add_zero]
  · intro x
    funext k
    obtain ⟨k, rfl⟩ := e.surjective k
    rcases k with x' | i
    · simp [col_apply, Pi.single_apply, eq_comm]
    · simp [col_apply]
  · exact hlast

end Matrices

/-! ### The stationary position -/

section Position

open _root_.Matrix

variable {n m X : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
  {L L' d : ℕ} {e : X ⊕ Fin L ≃ n} {e' : X ⊕ Fin L' ≃ m} {ε : n → ℂ}
  {η : m → ℂ} {w : n → ℝ} {w' : m → ℝ}

/-- **The stationary position.** Split the coordinates as `e : X ⊕ Fin L ≃ n` and
`e' : X ⊕ Fin L' ≃ m` with `L = L' + 2 d + 1`. Let the diagonal Gram matrices `ε` and `η` agree
and be nonzero on the common coordinates `X`, and have the alternating signs `+, -, …` on `Fin L`
and on `Fin L'`. Let the real weights `w` and `w'` agree on `X`, let `w` decrease strictly on
`Fin L` and `w'` increase strictly on `Fin L'`, with every weight of `w` there below every weight
of `w'`. Then there is a stationary position with `d + 1` vectors for these Gram matrices and the
diagonal weights, with `i₀` the identity on `X`, and in it `⟨v_{d+1}, v_{d+1}⟩ = (-1) ^ L'`. -/
theorem exists_isStationaryPosition (hL : L = L' + 2 * d + 1)
    (hεX : ∀ x, ε (e (.inl x)) = η (e' (.inl x))) (hηX : ∀ x, η (e' (.inl x)) ≠ 0)
    (hε : ∀ i : Fin L, ε (e (.inr i)) = (-1) ^ (i : ℕ))
    (hη : ∀ j : Fin L', η (e' (.inr j)) = (-1) ^ (j : ℕ))
    (hwX : ∀ x, w (e (.inl x)) = w' (e' (.inl x)))
    (hw : StrictAnti fun i ↦ w (e (.inr i))) (hw' : StrictMono fun j ↦ w' (e' (.inr j)))
    (hww' : ∀ i j, w (e (.inr i)) < w' (e' (.inr j))) :
    ∃ (v : Matrix n (Fin (d + 1)) ℂ) (i₀ : Matrix n m ℂ),
      IsStationaryPosition (diagonal ε) (diagonal η) (diagonal fun k ↦ (w k : ℂ))
        (diagonal fun l ↦ (w' l : ℂ)) (fun x ↦ e (.inl x)) (fun x ↦ e' (.inl x)) d v i₀ ∧
      (vᴴ * diagonal ε * v) (Fin.last d) (Fin.last d) = (-1) ^ L' := by
  classical
  exact ⟨_, _, isStationaryPosition_stationaryVec hL hw hw' hww' hεX hηX hε hη hwX (fun _ ↦ rfl)
    fun _ ↦ rfl⟩

/-- **The stationary position, with bounds.** In the situation of
`TauCeti.exists_isStationaryPosition`, let the weights of `w` on `Fin L` lie in `[-3 B, -B]` and
those of `w'` on `Fin L'` in `[0, B']`, with `1 ≤ B` and `0 ≤ B'`, and let any two of them on
`Fin L`, or on `Fin L'`, differ by at least `1` (as they do for distinct integers). Then the
stationary position can be chosen with the entries of `v`, of `i₀` and of `μ ^ c v₁` for
`c ≤ 2 d`, where `μ` is the diagonal weight on `n`, of modulus at most `(3 B + B') ^ L`. -/
theorem exists_isStationaryPosition_and_norm_le {B B' : ℝ} (hL : L = L' + 2 * d + 1)
    (hεX : ∀ x, ε (e (.inl x)) = η (e' (.inl x))) (hηX : ∀ x, η (e' (.inl x)) ≠ 0)
    (hε : ∀ i : Fin L, ε (e (.inr i)) = (-1) ^ (i : ℕ))
    (hη : ∀ j : Fin L', η (e' (.inr j)) = (-1) ^ (j : ℕ))
    (hwX : ∀ x, w (e (.inl x)) = w' (e' (.inl x)))
    (hw : StrictAnti fun i ↦ w (e (.inr i))) (hw' : StrictMono fun j ↦ w' (e' (.inr j)))
    (hB : 1 ≤ B) (hB' : 0 ≤ B') (hwI : ∀ i, w (e (.inr i)) ∈ Set.Icc (-3 * B) (-B))
    (hw'I : ∀ j, w' (e' (.inr j)) ∈ Set.Icc 0 B')
    (hwg : Pairwise fun i i' : Fin L ↦ 1 ≤ |w (e (.inr i)) - w (e (.inr i'))|)
    (hw'g : Pairwise fun j j' : Fin L' ↦ 1 ≤ |w' (e' (.inr j)) - w' (e' (.inr j'))|) :
    ∃ (v : Matrix n (Fin (d + 1)) ℂ) (i₀ : Matrix n m ℂ),
      IsStationaryPosition (diagonal ε) (diagonal η) (diagonal fun k ↦ (w k : ℂ))
        (diagonal fun l ↦ (w' l : ℂ)) (fun x ↦ e (.inl x)) (fun x ↦ e' (.inl x)) d v i₀ ∧
      (vᴴ * diagonal ε * v) (Fin.last d) (Fin.last d) = (-1) ^ L' ∧
      (∀ k c, ‖v k c‖ ≤ (3 * B + B') ^ L) ∧ (∀ k l, ‖i₀ k l‖ ≤ (3 * B + B') ^ L) ∧
      ∀ c ≤ 2 * d, ∀ k,
        ‖((diagonal fun k ↦ (w k : ℂ)) ^ c *ᵥ v.col 0) k‖ ≤ (3 * B + B') ^ L := by
  classical
  have hww' (i : Fin L) (j : Fin L') : w (e (.inr i)) < w' (e' (.inr j)) := by
    linarith [(hwI i).2, (hw'I j).1]
  have hD : 1 ≤ 3 * B + B' := by linarith
  -- The coordinates `[t ^ c q]_i` with `c + L' ≤ L` are bounded by `(3 B + B') ^ L`.
  have hflag (c : ℕ) (hc : c + L' ≤ L) (i : Fin L) :
      ‖((stationaryFlagCoord (fun i ↦ w (e (.inr i))) (fun j ↦ w' (e' (.inr j))) c i : ℝ) :
        ℂ)‖ ≤ (3 * B + B') ^ L := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (abs_stationaryFlagCoord_le hB hB' hwI hw'I hwg c i).trans
      (pow_le_pow_right₀ hD hc)
  obtain ⟨hS, hlast⟩ := isStationaryPosition_stationaryVec (d := d) hL hw hw' hww' hεX hηX hε hη
    hwX (fun _ ↦ rfl) fun _ ↦ rfl
  refine ⟨_, _, hS, hlast, ?_, ?_, ?_⟩
  · intro k c
    obtain ⟨k, rfl⟩ := e.surjective k
    rcases k with x | i
    · simpa using pow_nonneg (by linarith) L
    · simpa using hflag c (by have := c.is_lt; omega) i
  · intro k l
    obtain ⟨k, rfl⟩ := e.surjective k
    obtain ⟨l, rfl⟩ := e'.surjective l
    rcases k with x | i <;> rcases l with y | j
    · rw [stationaryIso_inl_inl]
      split_ifs <;> simp [one_le_pow₀ hD, pow_nonneg (by linarith : (0 : ℝ) ≤ 3 * B + B')]
    · simpa using pow_nonneg (by linarith) L
    · simpa using pow_nonneg (by linarith) L
    · rw [stationaryIso_inr_inr, Complex.norm_real, Real.norm_eq_abs]
      exact abs_stationaryIsoCoord_le hB hwI hw'I hwg hw'g (by omega) j i
  · intro c hc k
    rw [diagonal_pow, mulVec_diagonal]
    obtain ⟨k, rfl⟩ := e.surjective k
    rcases k with x | i
    · simpa using pow_nonneg (by linarith) L
    · simp only [Pi.pow_apply, col_apply, stationaryVec_inr, Fin.val_zero]
      have h := pow_mul_stationaryFlagCoord_zero (a := fun i ↦ w (e (.inr i)))
        (b := fun j ↦ w' (e' (.inr j))) c i
      beta_reduce at h
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, h]
      exact hflag c (by omega) i

end Position

end TauCeti
