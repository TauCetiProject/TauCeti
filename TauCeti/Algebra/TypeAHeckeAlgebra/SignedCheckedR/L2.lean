/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Algebra.TypeAHeckeAlgebra.AtomicModel.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.Star
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
public import TauCeti.Analysis.Normed.Lp.Finsupp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The signed checked R-matrix on `ℓ²`

Let `ι` be a linearly ordered alphabet whose letters are designated positive or negative by a
predicate `pos`, and let `s` be a scalar in `𝕜 = ℝ` or `ℂ`, with `Q = s ^ 2`. The signed checked
R-matrix `TauCeti.signedCheckedR pos s j k` acts on the finitely supported vectors of the word
space. This file extends it to a bounded operator `TauCeti.l2SignedCheckedR pos s j k` on the
Hilbert space `ℓ²(Fin n → ι, 𝕜)` of square-summable functions of words, a model of the Hilbert
tensor power `ℓ²(ι)^(⊗ n)` in which the words form an orthonormal basis. The alphabet may be
infinite. In this basis
the operator is given by the same formula as the algebraic one: on a word `w` whose letters at the
strands `j` and `k` are `a` and `b`, writing `w'` for the word with these two letters exchanged,

* if `a = b`, it multiplies `w` by `Q` when `a` is positive and by `-1` when `a` is negative;
* if `a < b`, it sends `w` to `(Q - 1) • w - s • w'`;
* if `b < a`, it sends `w` to `-(s • w')`.

It is the sum of a diagonal operator and of a diagonal operator composed with the unitary
exchanging the letters at `j` and `k`, so it is bounded, and it agrees with the algebraic operator
on the finitely supported vectors (`TauCeti.l2SignedCheckedR_toLp`). These vectors are dense, so
every identity between the algebraic operators passes to `ℓ²`: the quadratic relation, the braid
relation and the commutation of operators on disjoint pairs of strands. For real `s` the operator
is self-adjoint, since its matrix in the basis of words is real and symmetric. Its norm is at
most `max Q 1`: the space is the orthogonal sum of the lines of the words with `a = b` and of the
planes spanned by `w` and `w'` for `a < b`, on which it acts by the symmetric matrix
`[[Q - 1, -s], [-s, 0]]` with eigenvalues `Q` and `-1`. By the quadratic relation,
`(1 + Q)⁻¹ • (X + 1)` is then an orthogonal projection; it is the image of the eigenprojection
`(T + s⁻¹) / (s + s⁻¹)` of the Hecke generator `T = s⁻¹ • X`.

For a unit `q`, the rescaled operators `q⁻¹ • X` on adjacent strands give the representation
`TauCeti.TypeAHeckeAlgebra.l2SignedChecked pos q` of the type-A Hecke algebra on `ℓ²`, which
extends the algebraic representation `TauCeti.TypeAHeckeAlgebra.signedChecked pos q`. For real `q`
it is a star representation: the self-adjoint generators `T i` act by self-adjoint operators.
These are the operators of the atomic tensor models of the positive Markov traces on the Hecke
algebras, on countable alphabets of positive and negative letters.

## Main definitions

* `TauCeti.l2SignedCheckedR`: the signed checked R-matrix as a bounded operator on `ℓ²`.
* `TauCeti.TypeAHeckeAlgebra.l2SignedChecked`: the representation of the type-A Hecke algebra on
  `ℓ²` by the rescaled operators on adjacent strands.

## Main results

* `TauCeti.l2SignedCheckedR_apply`: the coefficient of a word in the image of a vector.
* `TauCeti.l2SignedCheckedR_toLp`: the operator extends the algebraic signed checked R-matrix.
* `TauCeti.l2SignedCheckedR_mul_self`, `TauCeti.l2SignedCheckedR_mul_comm` and
  `TauCeti.l2SignedCheckedR_braid`: the quadratic relation, distant commutation and the braid
  relation.
* `TauCeti.isSelfAdjoint_l2SignedCheckedR`: for real `s` the operator is self-adjoint.
* `TauCeti.norm_l2SignedCheckedR_le`: for real `s` its norm is at most `max (s ^ 2) 1`.
* `TauCeti.isStarProjection_smul_l2SignedCheckedR_add_one`: for real `s`, the operator
  `(1 + s ^ 2)⁻¹ • (X + 1)` is an orthogonal projection.
* `TauCeti.TypeAHeckeAlgebra.l2SignedChecked_toLp`: the `ℓ²` representation extends the algebraic
  one.
* `TauCeti.TypeAHeckeAlgebra.l2SignedChecked_star`: for real `q` it is a star representation.

## References

* Yu. A. Neretin, *Some remarks on traces on the infinite-dimensional Iwahori–Hecke algebra*,
  arXiv:2101.02133, §§1.6–1.7 and §3.1, for the signed product model.
-/

public section

open Finsupp
open scoped lp ENNReal InnerProductSpace

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [LinearOrder ι] (pos : ι → Prop) [DecidablePred pos]
  {n : ℕ}

/-- The signed checked R-matrix on the strands `j` and `k`, as a bounded operator on the Hilbert
space `ℓ²(Fin n → ι, 𝕜)` with the orthonormal basis of words. It is the diagonal operator with
entries `Q` or `-1` on the words whose letters at `j` and `k` agree (as that letter is positive or
negative), `Q - 1` on the words with `w j < w k`, and `0` otherwise, plus `-s` times the exchange
of the letters at `j` and `k` on the words where they differ; here `Q = s ^ 2`. -/
noncomputable def l2SignedCheckedR (s : 𝕜) (j k : Fin n) :
    ℓ²(Fin n → ι, 𝕜) →L[𝕜] ℓ²(Fin n → ι, 𝕜) :=
  lp.diagonalCLM ⟨fun w ↦ if w j = w k then (if pos (w j) then s ^ 2 else -1)
      else if w j < w k then s ^ 2 - 1 else 0, memℓp_infty_iff.2 ⟨‖s‖ ^ 2 + 1, by
        rintro _ ⟨w, rfl⟩
        dsimp only
        have h1 : ‖s ^ 2 - 1‖ ≤ ‖s‖ ^ 2 + 1 := (norm_sub_le _ _).trans (by simp [norm_pow])
        split_ifs <;> simp only [norm_pow, norm_neg, norm_one, norm_zero, h1] <;>
          nlinarith [sq_nonneg ‖s‖]⟩⟩ +
    lp.diagonalCLM ⟨fun w ↦ if w j = w k then 0 else -s, memℓp_infty_iff.2 ⟨‖s‖, by
        rintro _ ⟨w, rfl⟩
        dsimp only
        split_ifs <;> simp⟩⟩ ∘L
      (LinearIsometryEquiv.lpCongrLeft 2 𝕜 𝕜
        ((Equiv.swap j k).arrowCongr (Equiv.refl ι))).toContinuousLinearEquiv.toContinuousLinearMap

/-- The coefficient of a word `u` in the image of a vector `v` under the signed checked R-matrix
on `ℓ²`. It only involves the coefficients of `v` at `u` and at the word `u ∘ Equiv.swap j k`
exchanging the letters at `j` and `k`, as for the algebraic operator
(`TauCeti.signedCheckedR_apply`). -/
theorem l2SignedCheckedR_apply (s : 𝕜) (j k : Fin n) (v : ℓ²(Fin n → ι, 𝕜)) (u : Fin n → ι) :
    l2SignedCheckedR pos s j k v u =
      if u j = u k then (if pos (u j) then s ^ 2 else -1) * v u
      else if u j < u k then (s ^ 2 - 1) * v u - s * v (u ∘ Equiv.swap j k)
      else -(s * v (u ∘ Equiv.swap j k)) := by
  have hu : (Equiv.swap j k).arrowCongr (Equiv.refl ι) u = u ∘ Equiv.swap j k := by
    ext
    simp [Equiv.arrowCongr_apply]
  simp only [l2SignedCheckedR, _root_.add_apply, ContinuousLinearMap.comp_apply,
    lp.coeFn_add, Pi.add_apply, lp.diagonalCLM_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.lpCongrLeft_apply,
    Equiv.arrowCongr_symm, Equiv.refl_symm, Equiv.symm_swap, hu]
  split_ifs <;> ring

/-- **The signed checked R-matrix on `ℓ²` extends the algebraic one**: on a finitely supported
vector it agrees with `TauCeti.signedCheckedR`. -/
theorem l2SignedCheckedR_toLp (s : 𝕜) (j k : Fin n) (f : (Fin n → ι) →₀ 𝕜) :
    l2SignedCheckedR pos s j k (toLp 2 f) = toLp 2 (signedCheckedR pos s j k f) := by
  ext u
  simp only [l2SignedCheckedR_apply, coeFn_toLp, signedCheckedR_apply]

/-- The quadratic relation `X * X = (Q - 1) • X + Q • 1`, `Q = s ^ 2`, of the signed checked
R-matrix on `ℓ²`, that is `(X - Q) (X + 1) = 0`. -/
theorem l2SignedCheckedR_mul_self (s : 𝕜) (j k : Fin n) :
    l2SignedCheckedR pos s j k * l2SignedCheckedR pos s j k =
      (s ^ 2 - 1) • l2SignedCheckedR pos s j k + s ^ 2 • 1 := by
  refine lp.ext_continuousLinearMap_toLp (by simp) fun f ↦ ?_
  have h := congr($(signedCheckedR_mul_self pos s j k) f)
  simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply,
    one_apply_eq_self] at h
  simp only [mul_apply_eq_comp, _root_.add_apply,
    _root_.smul_apply, one_apply_eq_self, l2SignedCheckedR_toLp, h,
    map_add, toLp_smul]

/-- Signed checked R-matrices on `ℓ²` on disjoint pairs of strands commute. -/
theorem l2SignedCheckedR_mul_comm (s : 𝕜) {j k l m : Fin n} (h : [j, k, l, m].Nodup) :
    l2SignedCheckedR pos s j k * l2SignedCheckedR pos s l m =
      l2SignedCheckedR pos s l m * l2SignedCheckedR pos s j k := by
  refine lp.ext_continuousLinearMap_toLp (by simp) fun f ↦ ?_
  have h := congr($(signedCheckedR_mul_comm pos s h) f)
  simp only [mul_apply_eq_comp] at h
  simp only [mul_apply_eq_comp, l2SignedCheckedR_toLp, h]

/-- The braid relation for signed checked R-matrices on `ℓ²` on two pairs of strands sharing the
strand `k`. -/
theorem l2SignedCheckedR_braid (s : 𝕜) {j k l : Fin n} (hjk : j ≠ k) (hkl : k ≠ l) (hjl : j ≠ l) :
    l2SignedCheckedR pos s j k * l2SignedCheckedR pos s k l * l2SignedCheckedR pos s j k =
      l2SignedCheckedR pos s k l * l2SignedCheckedR pos s j k * l2SignedCheckedR pos s k l := by
  refine lp.ext_continuousLinearMap_toLp (by simp) fun f ↦ ?_
  have h := congr($(signedCheckedR_braid pos s hjk hkl hjl) f)
  simp only [mul_apply_eq_comp] at h
  simp only [mul_apply_eq_comp, l2SignedCheckedR_toLp, h]

/-- For self-adjoint `s` (a real scalar), **the signed checked R-matrix on `ℓ²` is self-adjoint**:
its matrix in the orthonormal basis of words is real and symmetric. -/
theorem isSelfAdjoint_l2SignedCheckedR {s : 𝕜} (hs : IsSelfAdjoint s) (j k : Fin n) :
    IsSelfAdjoint (l2SignedCheckedR pos s j k) := by
  classical
  -- The coordinates of a vector are its inner products with the basis words.
  have hcoord (x : ℓ²(Fin n → ι, 𝕜)) (u : Fin n → ι) : x u = ⟪lp.single 2 u (1 : 𝕜), x⟫_𝕜 := by
    simp [lp.inner_single_left]
  refine lp.ext_continuousLinearMap_toLp (by simp) fun f ↦ ?_
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single w a =>
    rw [← smul_single_one, toLp_smul, map_smul, map_smul, toLp_single]
    congr 1
    ext u
    rw [hcoord, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      ← inner_conj_symm, ← hcoord, ← toLp_single, ← toLp_single, l2SignedCheckedR_toLp,
      l2SignedCheckedR_toLp, toLp_apply, toLp_apply,
      (isSelfAdjoint_signedCheckedR_single_apply pos hs j k u w).conj_eq,
      signedCheckedR_single_apply_comm]

/-- The two-dimensional estimate behind the norm bound: on the plane spanned by a word with
`w j < w k` and the word with these letters exchanged, the signed checked R-matrix acts by the
symmetric matrix `[[Q - 1, -s], [-s, 0]]`, whose eigenvalues are `Q` and `-1`. -/
private theorem norm_sq_add_norm_sq_le {s : 𝕜} (hs : IsSelfAdjoint s) (x y : 𝕜) :
    ‖(s ^ 2 - 1) * x - s * y‖ ^ 2 + ‖-(s * x)‖ ^ 2 ≤
      max (‖s‖ ^ 2) 1 ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, s = r := RCLike.conj_eq_iff_real.1 hs.star_eq
  have h1 : ((r : 𝕜) ^ 2 - 1) = ((r ^ 2 - 1 : ℝ) : 𝕜) := by push_cast; ring
  rw [h1, norm_neg, RCLike.norm_ofReal, sq_abs]
  generalize hc : r ^ 2 - 1 = c
  simp only [RCLike.norm_sq_eq_def, map_sub, RCLike.re_ofReal_mul, RCLike.im_ofReal_mul]
  subst hc
  rcases le_total (r ^ 2) 1 with hr | hr
  · rw [max_eq_right hr]
    nlinarith [mul_nonneg (sub_nonneg.2 hr) (sq_nonneg (r * RCLike.re x - RCLike.re y)),
      mul_nonneg (sub_nonneg.2 hr) (sq_nonneg (r * RCLike.im x - RCLike.im y))]
  · rw [max_eq_left hr]
    nlinarith [mul_nonneg (sub_nonneg.2 hr) (sq_nonneg (RCLike.re x + r * RCLike.re y)),
      mul_nonneg (sub_nonneg.2 hr) (sq_nonneg (RCLike.im x + r * RCLike.im y))]

/-- For self-adjoint `s` (a real scalar), the norm of the signed checked R-matrix on `ℓ²` is at
most `max (s ^ 2) 1`, the larger absolute value of its eigenvalues `Q = s ^ 2` and `-1`. -/
theorem norm_l2SignedCheckedR_le {s : 𝕜} (hs : IsSelfAdjoint s) (j k : Fin n) :
    ‖l2SignedCheckedR pos s j k‖ ≤ max (‖s‖ ^ 2) 1 := by
  set M := max (‖s‖ ^ 2) 1
  set σ : (Fin n → ι) ≃ (Fin n → ι) := (Equiv.swap j k).arrowCongr (Equiv.refl ι)
  have hσ (u : Fin n → ι) : σ u = u ∘ Equiv.swap j k := by
    ext
    simp [σ, Equiv.arrowCongr_apply]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  set R := l2SignedCheckedR pos s j k
  -- Each word `u` is paired with `σ u`, exchanging its letters at `j` and `k`; on each pair the
  -- operator is bounded by `M`.
  have hpair (u : Fin n → ι) : ‖R v u‖ ^ 2 + ‖R v (σ u)‖ ^ 2 ≤
      M ^ 2 * (‖v u‖ ^ 2 + ‖v (σ u)‖ ^ 2) := by
    have hσσ : (u ∘ Equiv.swap j k) ∘ Equiv.swap j k = u := by
      ext
      simp
    simp only [R, l2SignedCheckedR_apply, hσ, hσσ]
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rcases lt_trichotomy (u j) (u k) with h | h | h
    · simp only [h.ne, h.ne', h, lt_asymm h, ↓reduceIte]
      exact norm_sq_add_norm_sq_le hs _ _
    · have hu : u ∘ Equiv.swap j k = u := by
        ext i
        simp only [Function.comp_apply, Equiv.swap_apply_def]
        split_ifs <;> simp_all
      have hlam : ‖if pos (u k) then s ^ 2 else -1‖ ≤ M := by
        split_ifs <;> simp [M, norm_pow]
      simp only [h, ↓reduceIte, hu, norm_mul]
      nlinarith [mul_le_mul hlam hlam (norm_nonneg _) (by positivity), sq_nonneg ‖v u‖,
        norm_nonneg (if pos (u k) then s ^ 2 else -1)]
    · simp only [h.ne, h.ne', h, lt_asymm h, ↓reduceIte]
      linarith [norm_sq_add_norm_sq_le hs (v (u ∘ Equiv.swap j k)) (v u)]
  -- Summing over all words counts every pair twice on both sides.
  have hp : 0 < (2 : ℝ≥0∞).toReal := by simp
  have hsum (x : ℓ²(Fin n → ι, 𝕜)) :
      HasSum (fun u ↦ ‖x u‖ ^ 2 + ‖x (σ u)‖ ^ 2) (‖x‖ ^ 2 + ‖x‖ ^ 2) := by
    have hx : HasSum (fun u ↦ ‖x u‖ ^ 2) (‖x‖ ^ 2) := by
      simpa using lp.hasSum_norm hp x
    exact hx.add ((σ.hasSum_iff (f := fun u ↦ ‖x u‖ ^ 2)).2 hx)
  have hle := hasSum_le hpair (hsum (R v)) ((hsum v).mul_left (M ^ 2))
  exact le_of_sq_le_sq (by nlinarith) (by positivity)

/-- For self-adjoint `s` (a real scalar), `(1 + Q)⁻¹ • (X + 1)`, `Q = s ^ 2`, is an orthogonal
projection, where `X` is the signed checked R-matrix on `ℓ²`. For a unit `s` it is the image of
the eigenprojection `(T + s⁻¹) / (s + s⁻¹)` of the Hecke generator `T = s⁻¹ • X`. -/
theorem isStarProjection_smul_l2SignedCheckedR_add_one {s : 𝕜} (hs : IsSelfAdjoint s)
    (j k : Fin n) :
    IsStarProjection ((1 + s ^ 2)⁻¹ • (l2SignedCheckedR pos s j k + 1)) := by
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, s = r := RCLike.conj_eq_iff_real.1 hs.star_eq
  have hQ : (1 + (r : 𝕜) ^ 2) ≠ 0 := by
    norm_cast
    positivity
  have hQ' : IsSelfAdjoint ((1 + (r : 𝕜) ^ 2)⁻¹) :=
    ((IsSelfAdjoint.one 𝕜).add (hs.pow 2)).inv₀
  -- The ambient type is given explicitly so that the star structure of the operators is found
  -- through their star ring structure.
  have hR := IsSelfAdjoint.add (R := ℓ²(Fin n → ι, 𝕜) →L[𝕜] ℓ²(Fin n → ι, 𝕜))
    (isSelfAdjoint_l2SignedCheckedR pos hs j k) (.one _)
  refine ⟨ContinuousLinearMap.ext fun x ↦ ?_, hQ'.smul hR⟩
  have h := congr($(l2SignedCheckedR_mul_self pos (r : 𝕜) j k) x)
  simp only [mul_apply_eq_comp, _root_.add_apply, _root_.smul_apply, one_apply_eq_self] at h ⊢
  simp only [map_smul, map_add, h]
  match_scalars <;> field_simp <;> ring

namespace TypeAHeckeAlgebra

variable (q : 𝕜ˣ)

/-- The representation of the type-A Hecke algebra on `n` strands on the Hilbert space
`ℓ²(Fin n → ι, 𝕜)` in which the generator `T i` acts by `q⁻¹` times the signed checked R-matrix on
the strands `i` and `i + 1`. It extends the algebraic representation
`TauCeti.TypeAHeckeAlgebra.signedChecked pos q` (`TauCeti.TypeAHeckeAlgebra.l2SignedChecked_toLp`).
-/
noncomputable def l2SignedChecked :
    TypeAHeckeAlgebra 𝕜 q n →ₐ[𝕜] ℓ²(Fin n → ι, 𝕜) →L[𝕜] ℓ²(Fin n → ι, 𝕜) :=
  lift (fun i ↦ ((q⁻¹ : 𝕜ˣ) : 𝕜) •
      l2SignedCheckedR pos (q : 𝕜) (BraidGroup.strand i) (BraidGroup.strandSucc i))
    (fun i ↦ lp.ext_continuousLinearMap_toLp (by simp) fun f ↦ by
      have h := congr(toLp 2 (signedChecked pos q $(T_mul_self (q := q) i) f))
      simp only [map_mul, map_add, map_smul, map_one, mul_apply_eq_comp, LinearMap.add_apply,
        LinearMap.smul_apply, one_apply_eq_self, signedChecked_T, toLp_smul] at h
      simpa [mul_apply_eq_comp, l2SignedCheckedR_toLp] using h)
    (fun h ↦ lp.ext_continuousLinearMap_toLp (by simp) fun f ↦ by
      simpa [mul_apply_eq_comp, l2SignedCheckedR_toLp] using
        congr(toLp 2 (signedChecked pos q $(T_braid (q := q) (.inl h)) f)))
    (fun h ↦ lp.ext_continuousLinearMap_toLp (by simp) fun f ↦ by
      simpa [mul_apply_eq_comp, l2SignedCheckedR_toLp] using
        congr(toLp 2 (signedChecked pos q $((commute_T (q := q) (.inl h)).eq) f)))

/-- In the representation on `ℓ²`, the generator `T i` acts by `q⁻¹` times the signed checked
R-matrix on the strands `i` and `i + 1`. -/
@[simp]
theorem l2SignedChecked_T (i : Fin (n - 1)) :
    l2SignedChecked pos q (T q i) =
      ((q⁻¹ : 𝕜ˣ) : 𝕜) • l2SignedCheckedR pos (q : 𝕜) (BraidGroup.strand i)
        (BraidGroup.strandSucc i) := by
  rw [l2SignedChecked, lift_T]

/-- **The representation on `ℓ²` extends the algebraic one**: on a finitely supported vector,
every element of the Hecke algebra acts as in `TauCeti.TypeAHeckeAlgebra.signedChecked pos q`. -/
theorem l2SignedChecked_toLp (x : TypeAHeckeAlgebra 𝕜 q n) (f : (Fin n → ι) →₀ 𝕜) :
    l2SignedChecked pos q x (toLp 2 f) = toLp 2 (signedChecked pos q x f) := by
  have hx : x ∈ Algebra.adjoin 𝕜 (Set.range (T (n := n) q)) := by
    rw [adjoin_range_T]
    trivial
  induction hx using Algebra.adjoin_induction generalizing f with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    simp [l2SignedCheckedR_toLp]
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | add y z _ _ hy hz => simp only [map_add, _root_.add_apply, LinearMap.add_apply, hy, hz]
  | mul y z _ _ hy hz => simp only [map_mul, mul_apply_eq_comp, hy, hz]

/-- **The representation on `ℓ²` is a star representation** for a self-adjoint (real) parameter
`q`: the self-adjoint generators `T i` act by self-adjoint operators. -/
theorem l2SignedChecked_star [hq : Fact (IsSelfAdjoint (q : 𝕜))] (x : TypeAHeckeAlgebra 𝕜 q n) :
    l2SignedChecked pos q (star x) = star (l2SignedChecked pos q x) := by
  have hx : x ∈ Algebra.adjoin 𝕜 (Set.range (T (n := n) q)) := by
    rw [adjoin_range_T]
    trivial
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    have hinv : IsSelfAdjoint ((q⁻¹ : 𝕜ˣ) : 𝕜) := by
      simpa only [Ring.inverse_unit] using hq.out.ringInverse
    rw [star_T, l2SignedChecked_T,
      (hinv.smul (isSelfAdjoint_l2SignedCheckedR pos hq.out _ _)).star_eq]
  | algebraMap r => simp [← algebraMap_star_comm]
  | add y z _ _ hy hz =>
    simp only [star_add, map_add, hy, hz, ContinuousLinearMap.star_eq_adjoint]
  | mul y z _ _ hy hz => simp only [star_mul, map_mul, hy, hz]

end TypeAHeckeAlgebra

end TauCeti
