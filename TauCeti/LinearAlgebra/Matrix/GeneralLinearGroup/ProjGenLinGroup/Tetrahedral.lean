/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.KleinFour
import Mathlib.Tactic.LinearCombination
import TauCeti.GroupTheory.TriangleGroup.Polyhedral
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NormalForm
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Determinant kernels with a line, and the tetrahedral exception

Let `K` be an algebraically closed field with `2 ≠ 0` and `ρ : G →* GL₂(K)` a representation of a
group whose determinant is not trivial. Suppose that every `g` with `det ρ(g) ≠ 1` satisfies

`(tr ρ(g))² = (1 + det ρ(g))²`,

that is, `1` or `-1` is an eigenvalue of `ρ(g)`. Then the kernel `H` of `det ∘ ρ` fixes a line,
unless the determinant has image of order three, the projective image of `ρ` is the tetrahedral
group `A₄` and the projective image of `H` is the Klein four group `(ℤ/2)²`, which fixes no line
(`MonoidHom.hasInvariantLine_ker_det_or_tetrahedral`). This is the finite-group lemma behind the
hypothesis "`[F(ζ_p) : F] ≠ 3` or the projective image is not `A₄`" in the potentially
Barsotti–Tate automorphy lifting theorem of Caraiani and Newton. No finiteness of `G` is needed.

The proof does not use Dickson's classification of the finite subgroups of `PGL₂`. Choose `x`
with `δ = det ρ(x) ≠ 1`. The trace condition makes the eigenvalues of `ρ(x)` the distinct numbers
`ε` and `ε δ` for a sign `ε`, so in a suitable basis `ρ(x) = diag(u, v)`. For `h ∈ H` with
diagonal entries `a` and `e`, the trace conditions for `x h` and `x⁻¹ h` read
`(u a + v e)² = (1 + δ)² = (v a + u e)²`, so `a = ± e` unless `δ = -1`, in which case the first
alone gives `a = e`. If `δ ^ 3 ≠ 1` and `δ ≠ -1`, the condition for `x² h` excludes `a = -e ≠ 0`.
So every element of `H` has equal diagonal entries, and such a family of matrices has a common
eigenvector. If `δ` is a primitive cube root of unity, an element of `H` is either `±1` plus a
nilpotent matrix, or traceless with `3 a² + 1 = 0`. The two kinds cannot be mixed nontrivially,
so either all elements are of the first kind, and `H` again fixes a line, or every class of `H` in
`PGL₂(K)` has order at most two, and `H` has Klein four projective image
(`MonoidHom.isKleinFour_projectiveImage_of_forall_mk_sq_eq_one`).

In the second case, Cayley–Hamilton shows that `ρ(g) ^ 3` is scalar whenever `det ρ(g) ≠ 1`. So
the class `b` of `ρ(x)` has order three, `(b a) ^ 3 = 1` for every class `a` of `H`, and `b`
commutes with no nontrivial class of `H`. Hence `a`, `b` and `(b a)⁻¹` satisfy the relations of
the triangle group `Δ(2, 3, 3) ≅ A₄` and generate a projective image of order `12`.

## Main results

* `MonoidHom.hasInvariantLine_ker_det_of_pow_three_ne_one`: if some `det ρ(g)` is not a cube root
  of unity, the determinant kernel fixes a line.
* `MonoidHom.isKleinFour_projectiveImage_ker_det`: if every `det ρ(g)` is a cube root of unity and
  the determinant kernel fixes no line, its projective image is a Klein four group.
* `MonoidHom.natCard_range_det_eq_three`: if every `det ρ(g)` is a cube root of unity and some is
  not `1`, the determinant has image of order three.
* `MonoidHom.nonempty_projectiveImage_mulEquiv_alternatingGroup`: in that case the projective
  image of `ρ` is isomorphic to `A₄`.
* `MonoidHom.hasInvariantLine_ker_det_or_tetrahedral`: the determinant kernel fixes a line, or the
  determinant has image of order three, the projective image is `A₄` and the determinant kernel
  has Klein four projective image and fixes no line.

## References

* A. Caraiani and J. Newton, *On the modularity of elliptic curves over imaginary quadratic
  fields*, Lemma 5.6.5, pp. 85–86.
* H. Darmon, F. Diamond and R. Taylor, *Fermat's Last Theorem*, Lemma 4.11.
-/

public section

open Matrix

open scoped MatrixGroups

namespace MonoidHom

variable {K : Type*} [Field K]

/-! ### Computations with entries -/

/-- A `2 × 2` matrix with trace `2 a` and determinant `a ^ 2`, such as a scalar matrix or a Jordan
block, cannot satisfy `trace² = (1 + det)²` unless its determinant is `1`. -/
private theorem det_eq_one_of_trace_sq {M : Matrix (Fin 2) (Fin 2) K} {a : K}
    (htr : M.trace = 2 * a) (hdet : M.det = a ^ 2) (h : M.trace ^ 2 = (1 + M.det) ^ 2) :
    M.det = 1 := by
  rw [htr, hdet] at h
  have h1 : (a ^ 2 - 1) ^ 2 = 0 := by linear_combination -h
  rw [hdet]
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)

/-- The trace conditions at `x`, `x * h` and `x⁻¹ * h`, for `ρ x = diag(u, v)` and `h` with diagonal
entries `a`, `e`, force `a = e` or `a = -e` once `u + v ≠ 0`. -/
private theorem mul_eq_zero_of_trace_sq {u v a e : K} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v)
    (hs : u + v ≠ 0) (h₁ : (u * a + v * e) ^ 2 = (1 + u * v) ^ 2)
    (h₂ : (u⁻¹ * a + v⁻¹ * e) ^ 2 = (1 + u⁻¹ * v⁻¹) ^ 2) : (a - e) * (a + e) = 0 := by
  have hinv : (v * a + u * e) ^ 2 = (u * v + 1) ^ 2 := by
    have e₁ : u * v * (u⁻¹ * a + v⁻¹ * e) = v * a + u * e := by field_simp
    have e₂ : u * v * (1 + u⁻¹ * v⁻¹) = u * v + 1 := by field_simp
    rw [← e₁, ← e₂, mul_pow, h₂, ← mul_pow]
  have hfac : ((u - v) * (u + v)) * ((a - e) * (a + e)) = 0 := by linear_combination h₁ - hinv
  exact (mul_eq_zero.1 hfac).resolve_left (mul_ne_zero (sub_ne_zero.2 huv) hs)

/-- **The generic case, on entries.** For `ρ x = diag(u, v)` with `(u v) ^ 3 ≠ 1`, the trace
conditions at `x`, `x * h`, `x⁻¹ * h` and `x * x * h` force the diagonal entries `a`, `e` of
`ρ h` to agree. -/
private theorem eq_of_trace_sq {u v a e : K} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : u ≠ v) (hδ : (u * v) ^ 3 ≠ 1) (hX : (u + v) ^ 2 = (1 + u * v) ^ 2)
    (h₁ : (u * a + v * e) ^ 2 = (1 + u * v) ^ 2)
    (h₂ : (u⁻¹ * a + v⁻¹ * e) ^ 2 = (1 + u⁻¹ * v⁻¹) ^ 2)
    (h₃ : (u * v) ^ 2 ≠ 1 → (u ^ 2 * a + v ^ 2 * e) ^ 2 = (1 + u ^ 2 * v ^ 2) ^ 2) : a = e := by
  by_cases hδ₁ : u * v = -1
  · -- Then `u + v = 0`, and the condition at `x * h` reads `(u (a - e))² = 0`.
    rw [hδ₁, add_neg_cancel, sq (0 : K), mul_zero] at hX
    have hvu : v = -u := by linear_combination pow_eq_zero_iff two_ne_zero |>.1 hX
    rw [hδ₁, add_neg_cancel, hvu] at h₁
    have h0 : u * (a - e) = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination h₁)
    exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hu)
  have hδ₂ : (u * v) ^ 2 ≠ 1 := by
    intro h
    rcases sq_eq_one_iff.1 h with h | h
    · exact hδ (by rw [h, one_pow])
    · exact hδ₁ h
  have hs : u + v ≠ 0 := by
    intro h
    rw [h, sq (0 : K), mul_zero, eq_comm, sq_eq_zero_iff, add_comm, add_eq_zero_iff_eq_neg] at hX
    exact hδ₁ hX
  rcases mul_eq_zero.1 (mul_eq_zero_of_trace_sq hu hv huv hs h₁ h₂) with h | h
  · exact sub_eq_zero.1 h
  · -- In characteristic `2`, `e = -a` is `e = a`; otherwise it is excluded by the condition at
    -- `x * x * h`.
    by_cases h2 : (2 : K) = 0
    · linear_combination h - e * h2
    have he : e = -a := by linear_combination h
    have h₃ := h₃ hδ₂
    rw [he] at h₁ h₃
    have key : (2 * 2 * (u * v)) * ((u * v) ^ 2 + u * v + 1) = 0 := by
      linear_combination h₃ - (u + v) ^ 2 * h₁ - (1 + u * v) ^ 2 * hX
    have hcube : (u * v) ^ 2 + u * v + 1 ≠ 0 := by
      intro h0
      exact hδ (by linear_combination (u * v - 1) * h0)
    exact absurd key (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) (mul_ne_zero hu hv)) hcube)

/-- **The cube-root case, on entries.** For `ρ x = diag(u, v)` with `u v` a primitive cube root of
unity, the trace conditions at `x`, `x * h` and `x⁻¹ * h` force the diagonal entries `a`, `e` of
`ρ h` to satisfy `e = a` and `a² = 1`, or `e = -a` and `3 a² + 1 = 0`. -/
private theorem eq_or_eq_neg_of_trace_sq {u v a e : K} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v)
    (hδ : (u * v) ^ 2 + u * v + 1 = 0) (hX : (u + v) ^ 2 = (1 + u * v) ^ 2)
    (h₁ : (u * a + v * e) ^ 2 = (1 + u * v) ^ 2)
    (h₂ : (u⁻¹ * a + v⁻¹ * e) ^ 2 = (1 + u⁻¹ * v⁻¹) ^ 2) :
    (e = a ∧ a ^ 2 = 1) ∨ (e = -a ∧ 3 * a ^ 2 + 1 = 0) := by
  have hs : u + v ≠ 0 := by
    intro h
    rw [h, sq (0 : K), mul_zero, eq_comm, sq_eq_zero_iff, add_comm, add_eq_zero_iff_eq_neg] at hX
    rw [hX] at hδ
    norm_num at hδ
  rcases mul_eq_zero.1 (mul_eq_zero_of_trace_sq hu hv huv hs h₁ h₂) with h | h
  · have he : e = a := by linear_combination -h
    rw [he] at h₁
    refine Or.inl ⟨he, ?_⟩
    have h0 : (u + v) ^ 2 * (a ^ 2 - 1) = 0 := by linear_combination h₁ - hX
    exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left (pow_ne_zero 2 hs))
  · have he : e = -a := by linear_combination h
    rw [he] at h₁
    refine Or.inr ⟨he, ?_⟩
    have h0 : (u * v) * (3 * a ^ 2 + 1) = 0 := by
      linear_combination -h₁ + a ^ 2 * hX - (1 - a ^ 2) * hδ
    exact (mul_eq_zero.1 h0).resolve_left (mul_ne_zero hu hv)

/-- The two kinds of elements of the determinant kernel in the cube-root case, for its diagonal
entries: `±1` plus a nilpotent matrix, or traceless with `3 a² + 1 = 0`. -/
private def CubeRootShape (A : Matrix (Fin 2) (Fin 2) K) : Prop :=
  (A 1 1 = A 0 0 ∧ A 0 0 ^ 2 = 1) ∨ (A 1 1 = -A 0 0 ∧ 3 * A 0 0 ^ 2 + 1 = 0)

/-- **The two kinds do not mix.** If `T` is traceless with `3 a² + 1 = 0`, `U` has equal diagonal
entries `±1`, both have determinant one, and `T * U` and `U * T` are again of one of the two kinds,
then `U = ±1`. -/
private theorem off_diag_eq_zero_of_cubeRootShape (h2 : (2 : K) ≠ 0)
    {T U : Matrix (Fin 2) (Fin 2) K} (hT : T 1 1 = -T 0 0) (hT3 : 3 * T 0 0 ^ 2 + 1 = 0)
    (hTdet : T.det = 1) (hU : U 1 1 = U 0 0) (hU1 : U 0 0 ^ 2 = 1) (hUdet : U.det = 1)
    (hTU : CubeRootShape (T * U)) (hUT : CubeRootShape (U * T)) : U 0 1 = 0 ∧ U 1 0 = 0 := by
  simp only [CubeRootShape, Matrix.mul_apply, Fin.sum_univ_two, hT, hU] at hTU hUT
  rw [det_fin_two, hT] at hTdet
  rw [det_fin_two, hU] at hUdet
  -- The off-diagonal entries of `T` are nonzero, and `T 0 0 ^ 2 ≠ 1`.
  have hβγ : T 0 1 * T 1 0 ≠ 0 := by
    intro h0
    exact h2 (by linear_combination -3 * hTdet - hT3 - 3 * h0)
  have hα : T 0 0 ^ 2 ≠ 1 := by
    intro h1
    exact mul_ne_zero h2 h2 (by linear_combination hT3 - 3 * h1)
  have htt : U 0 1 * U 1 0 = 0 := by linear_combination hU1 - hUdet
  rcases mul_eq_zero.1 htt with h | h
  · refine ⟨h, ?_⟩
    rw [h] at hUT
    rcases hUT with ⟨-, h1⟩ | ⟨h1, -⟩
    · exact absurd (by linear_combination h1 - T 0 0 ^ 2 * hU1) hα
    · have h0 : U 1 0 * T 0 1 = 0 := by linear_combination h1
      exact (mul_eq_zero.1 h0).resolve_right (left_ne_zero_of_mul hβγ)
  · refine ⟨?_, h⟩
    rw [h] at hTU
    rcases hTU with ⟨-, h1⟩ | ⟨h1, -⟩
    · exact absurd (by linear_combination h1 - T 0 0 ^ 2 * hU1) hα
    · have h0 : T 1 0 * U 0 1 = 0 := by linear_combination h1
      exact (mul_eq_zero.1 h0).resolve_left (right_ne_zero_of_mul hβγ)

/-! ### Representations by matrices with equal diagonal entries -/

/-- **Equal diagonal entries give an invariant line.** Over an algebraically closed field, if
every `ρ g` has equal diagonal entries, then `ρ` has an invariant line. Indeed, the diagonal
entries of products then force `ρ g` to be `a + b N` for one fixed matrix `N = !![0, 1; r, 0]`, and
an eigenvector `(1, s)` of `N`, with `s² = r`, is a common eigenvector. -/
private theorem hasInvariantLine_of_forall_apply_one_one_eq {G : Type*} [Monoid G] [IsAlgClosed K]
    {ρ : G →* GL (Fin 2) K} (hρ : ∀ g, (ρ g : Matrix (Fin 2) (Fin 2) K) 1 1 = (ρ g) 0 0) :
    ρ.HasInvariantLine := by
  by_cases hb : ∀ g, (ρ g : Matrix (Fin 2) (Fin 2) K) 0 1 = 0
  · -- The second basis vector is a common eigenvector.
    refine hasInvariantLine_iff_exists_mulVec_eq_smul.2
      ⟨Pi.single 1 1, by simp, fun g ↦ ⟨(ρ g : Matrix (Fin 2) (Fin 2) K) 1 1, ?_⟩⟩
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, hb g]
  obtain ⟨g₀, hg₀⟩ := not_forall.1 hb
  obtain ⟨s, hs⟩ := IsAlgClosed.isSquare
    ((ρ g₀ : Matrix (Fin 2) (Fin 2) K) 1 0 / (ρ g₀ : Matrix (Fin 2) (Fin 2) K) 0 1)
  refine hasInvariantLine_iff_exists_mulVec_eq_smul.2 ⟨![1, s], by simp, fun g ↦ ?_⟩
  -- The equal diagonal entries of `ρ (g * g₀)` relate the off-diagonal entries of `ρ g`.
  have hprod := hρ (g * g₀)
  rw [map_mul, Units.val_mul] at hprod
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hρ g, hρ g₀] at hprod
  have hc : (ρ g : Matrix (Fin 2) (Fin 2) K) 1 0 =
      (ρ g : Matrix (Fin 2) (Fin 2) K) 0 1 * (s * s) := by
    rw [← hs, mul_div_assoc', eq_div_iff hg₀]
    linear_combination hprod
  refine ⟨(ρ g : Matrix (Fin 2) (Fin 2) K) 0 0 + (ρ g : Matrix (Fin 2) (Fin 2) K) 0 1 * s, ?_⟩
  ext i
  fin_cases i
  · simp [mulVec, dotProduct, Fin.sum_univ_two]
  · simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul, hρ g, hc]
    ring

/-! ### Diagonalizing an element of nontrivial determinant -/

variable {G : Type*} [Group G] {ρ : G →* GL (Fin 2) K}

/-- The trace condition for `ρ g`, as an identity of matrix entries. -/
private theorem trace_sq_of_det_ne_one
    (htrace : ∀ g, GeneralLinearGroup.det (ρ g) ≠ 1 →
      (ρ g : Matrix (Fin 2) (Fin 2) K).trace ^ 2 = (1 + (GeneralLinearGroup.det (ρ g) : K)) ^ 2)
    {g : G} (hg : (ρ g : Matrix (Fin 2) (Fin 2) K).det ≠ 1) :
    (ρ g : Matrix (Fin 2) (Fin 2) K).trace ^ 2 =
      (1 + (ρ g : Matrix (Fin 2) (Fin 2) K).det) ^ 2 := by
  have h : GeneralLinearGroup.det (ρ g) ≠ 1 := fun h ↦ hg (by
    rw [← GeneralLinearGroup.val_det_apply, h, Units.val_one])
  rw [← GeneralLinearGroup.val_det_apply]
  exact htrace g h

/-- A matrix with determinant `≠ 1` and `trace² = (1 + det)²` is not scalar. -/
private theorem not_mem_range_scalar_of_trace_sq {M : Matrix (Fin 2) (Fin 2) K} (hdet : M.det ≠ 1)
    (htr : M.trace ^ 2 = (1 + M.det) ^ 2) : M ∉ Set.range (Matrix.scalar (Fin 2)) := by
  rintro ⟨c, rfl⟩
  refine hdet (det_eq_one_of_trace_sq (a := c) ?_ ?_ htr)
  · simp [Matrix.scalar_apply, two_mul]
  · simp [Matrix.scalar_apply, sq]

/-- An invertible `2 × 2` matrix with determinant `≠ 1` and `trace² = (1 + det)²` is conjugate to a
diagonal matrix with distinct entries. -/
private theorem exists_conj_eq_diagGL [IsAlgClosed K] {X : GL (Fin 2) K}
    (hdet : (X : Matrix (Fin 2) (Fin 2) K).det ≠ 1)
    (htr : (X : Matrix (Fin 2) (Fin 2) K).trace ^ 2 =
      (1 + (X : Matrix (Fin 2) (Fin 2) K).det) ^ 2) :
    ∃ (P : GL (Fin 2) K) (u v : Kˣ), u ≠ v ∧ P * X * P⁻¹ = TauCeti.diagGL ![u, v] := by
  rcases TauCeti.exists_isConj_diagGL_or_jordanGL_one (not_mem_range_scalar_of_trace_sq hdet htr)
    with ⟨u, v, huv, h⟩ | ⟨a, h⟩
  · obtain ⟨P, hP⟩ := isConj_iff.1 h
    exact ⟨P, u, v, huv, hP⟩
  · obtain ⟨P, hP⟩ := isConj_iff.1 h
    have hconj : ((P * X * P⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
        (P : Matrix (Fin 2) (Fin 2) K) * X * (↑P⁻¹ : Matrix (Fin 2) (Fin 2) K) := by
      simp only [Units.val_mul]
    have htr' := Matrix.trace_units_conj P (X : Matrix (Fin 2) (Fin 2) K)
    have hdet' := Matrix.det_units_conj P (X : Matrix (Fin 2) (Fin 2) K)
    rw [← hconj, hP, TauCeti.coe_jordanGL] at htr' hdet'
    refine absurd (det_eq_one_of_trace_sq (a := (a : K)) ?_ ?_ htr) hdet
    · rw [← htr']
      simp [trace_fin_two, two_mul]
    · rw [← hdet']
      simp [det_fin_two, sq]

/-- Under the trace condition, a change of basis `P` makes `ρ x` diagonal with distinct entries as
soon as `det ρ(x) ≠ 1`. -/
private theorem exists_conj_comp_eq_diagGL [IsAlgClosed K]
    (htrace : ∀ g, GeneralLinearGroup.det (ρ g) ≠ 1 →
      (ρ g : Matrix (Fin 2) (Fin 2) K).trace ^ 2 = (1 + (GeneralLinearGroup.det (ρ g) : K)) ^ 2)
    {x : G} (hx : GeneralLinearGroup.det (ρ x) ≠ 1) :
    ∃ (P : GL (Fin 2) K) (u v : Kˣ), u ≠ v ∧
      ((MulAut.conj P : GL (Fin 2) K →* GL (Fin 2) K).comp ρ) x = TauCeti.diagGL ![u, v] := by
  have hx' : (ρ x : Matrix (Fin 2) (Fin 2) K).det ≠ 1 := fun h ↦ hx (Units.ext (by
    rw [GeneralLinearGroup.val_det_apply, h, Units.val_one]))
  obtain ⟨P, u, v, huv, hP⟩ := exists_conj_eq_diagGL hx' (trace_sq_of_det_ne_one htrace hx')
  exact ⟨P, u, v, huv, by simpa [MulAut.conj_apply] using hP⟩

/-! ### Elements of the determinant kernel in a diagonalizing basis -/

/-- The trace and determinant of `diag(t 0, t 1) * A`. -/
private theorem trace_det_diagGL_mul (t : Fin 2 → Kˣ) (A : Matrix (Fin 2) (Fin 2) K) :
    ((TauCeti.diagGL t : Matrix (Fin 2) (Fin 2) K) * A).trace = t 0 * A 0 0 + t 1 * A 1 1 ∧
      ((TauCeti.diagGL t : Matrix (Fin 2) (Fin 2) K) * A).det = t 0 * t 1 * A.det := by
  simp [TauCeti.diagGL_coe, trace_fin_two, det_mul, Fin.prod_univ_two]

variable {σ : G →* GL (Fin 2) K}

/-- The trace conditions at `x`, `x * h`, `x⁻¹ * h` and `x * x * h`, for `σ x = diag(u, v)` and
`h` in the determinant kernel, on the diagonal entries of `σ h`. -/
private theorem trace_sq_entries
    (hM : ∀ g, (σ g : Matrix (Fin 2) (Fin 2) K).det ≠ 1 →
      (σ g : Matrix (Fin 2) (Fin 2) K).trace ^ 2 = (1 + (σ g : Matrix (Fin 2) (Fin 2) K).det) ^ 2)
    {x : G} {u v : Kˣ} (hx : σ x = TauCeti.diagGL ![u, v]) (hδ : (u : K) * v ≠ 1) {h : G}
    (hh : (σ h : Matrix (Fin 2) (Fin 2) K).det = 1) :
    ((u : K) + v) ^ 2 = (1 + u * v) ^ 2 ∧
      (u * (σ h : Matrix (Fin 2) (Fin 2) K) 0 0 + v * (σ h : Matrix (Fin 2) (Fin 2) K) 1 1) ^ 2 =
        (1 + u * v) ^ 2 ∧
      ((u : K)⁻¹ * (σ h : Matrix (Fin 2) (Fin 2) K) 0 0 +
        (v : K)⁻¹ * (σ h : Matrix (Fin 2) (Fin 2) K) 1 1) ^ 2 = (1 + (u : K)⁻¹ * (v : K)⁻¹) ^ 2 ∧
      (((u : K) * v) ^ 2 ≠ 1 →
        ((u : K) ^ 2 * (σ h : Matrix (Fin 2) (Fin 2) K) 0 0 +
          (v : K) ^ 2 * (σ h : Matrix (Fin 2) (Fin 2) K) 1 1) ^ 2 =
          (1 + (u : K) ^ 2 * (v : K) ^ 2) ^ 2) := by
  -- `σ (y * h) = diag(t 0, t 1) * σ h` for `y = x`, `x⁻¹` and `x * x`.
  have hcond (y : G) (t : Fin 2 → Kˣ) (hy : σ y = TauCeti.diagGL t) (ht : (t 0 : K) * t 1 ≠ 1) :
      ((t 0 : K) * (σ h : Matrix (Fin 2) (Fin 2) K) 0 0 +
        t 1 * (σ h : Matrix (Fin 2) (Fin 2) K) 1 1) ^ 2 = (1 + t 0 * t 1) ^ 2 := by
    have hyh : (σ (y * h) : Matrix (Fin 2) (Fin 2) K) =
        (TauCeti.diagGL t : Matrix (Fin 2) (Fin 2) K) * σ h := by
      rw [map_mul, hy, Units.val_mul]
    obtain ⟨htr, hdet⟩ := trace_det_diagGL_mul t (σ h : Matrix (Fin 2) (Fin 2) K)
    have := hM (y * h) (by rw [hyh, hdet, hh, mul_one]; exact ht)
    rwa [hyh, htr, hdet, hh, mul_one] at this
  have hinv : σ x⁻¹ = TauCeti.diagGL ![u⁻¹, v⁻¹] := by
    rw [map_inv, hx, ← map_inv]
    congr 1
    ext i
    fin_cases i <;> rfl
  have hsq : σ (x * x) = TauCeti.diagGL ![u ^ 2, v ^ 2] := by
    rw [map_mul, hx, ← map_mul]
    congr 1
    ext i
    fin_cases i <;> simp [sq]
  refine ⟨?_, ?_, ?_, fun hδ₂ ↦ ?_⟩
  · obtain ⟨htr, hdet⟩ := trace_det_diagGL_mul ![u, v] 1
    simp only [det_one, mul_one, one_apply_eq] at htr hdet
    have := hM x (by rw [hx, hdet]; simpa using hδ)
    rw [hx, htr, hdet] at this
    simpa using this
  · simpa using hcond x ![u, v] hx (by simpa using hδ)
  · simpa using hcond x⁻¹ ![u⁻¹, v⁻¹] hinv (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_inv_eq_inv_val]
      rw [← mul_inv, Ne, inv_eq_one]
      exact hδ)
  · simpa using hcond (x * x) ![u ^ 2, v ^ 2] hsq (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_pow_eq_pow_val]
      rwa [← mul_pow])

/-! ### The generic case: a determinant that is not a cube root of unity -/

/-- The conjugate of `ρ` by `P` has the same traces and determinants as `ρ`, so it satisfies the
trace condition, as an identity of matrix entries. -/
private theorem conj_trace_det (P : GL (Fin 2) K) (g : G) :
    (((MulAut.conj P : GL (Fin 2) K →* GL (Fin 2) K).comp ρ) g :
        Matrix (Fin 2) (Fin 2) K).trace = (ρ g : Matrix (Fin 2) (Fin 2) K).trace ∧
      (((MulAut.conj P : GL (Fin 2) K →* GL (Fin 2) K).comp ρ) g :
        Matrix (Fin 2) (Fin 2) K).det = (ρ g : Matrix (Fin 2) (Fin 2) K).det := by
  exact ⟨trace_units_conj P _, det_units_conj P _⟩

/-- The determinant of `ρ x` is the product of the entries of a diagonal conjugate. -/
private theorem val_det_eq_of_conj_eq_diagGL {P : GL (Fin 2) K} {x : G} {u v : Kˣ}
    (hP : ((MulAut.conj P : GL (Fin 2) K →* GL (Fin 2) K).comp ρ) x = TauCeti.diagGL ![u, v]) :
    (GeneralLinearGroup.det (ρ x) : K) = u * v := by
  rw [GeneralLinearGroup.val_det_apply, ← (conj_trace_det P x).2, hP]
  simp

/-- The trace condition for the conjugate of `ρ` by `P`, as an identity of matrix entries. -/
private theorem conj_trace_sq
    (htrace : ∀ g, GeneralLinearGroup.det (ρ g) ≠ 1 →
      (ρ g : Matrix (Fin 2) (Fin 2) K).trace ^ 2 = (1 + (GeneralLinearGroup.det (ρ g) : K)) ^ 2)
    (P : GL (Fin 2) K) (g : G)
    (hg : (((MulAut.conj P : GL (Fin 2) K →* GL (Fin 2) K).comp ρ) g :
      Matrix (Fin 2) (Fin 2) K).det ≠ 1) :
    (((MulAut.conj P : GL (Fin 2) K →* GL (Fin 2) K).comp ρ) g :
        Matrix (Fin 2) (Fin 2) K).trace ^ 2 =
      (1 + (((MulAut.conj P : GL (Fin 2) K →* GL (Fin 2) K).comp ρ) g :
        Matrix (Fin 2) (Fin 2) K).det) ^ 2 := by
  rw [(conj_trace_det P g).2] at hg ⊢
  rw [(conj_trace_det P g).1]
  exact trace_sq_of_det_ne_one htrace hg

/-- An element of the determinant kernel has determinant one as a matrix. -/
private theorem det_eq_one_of_mem_ker {g : G} (hg : g ∈ (GeneralLinearGroup.det.comp ρ).ker) :
    (ρ g : Matrix (Fin 2) (Fin 2) K).det = 1 := by
  rw [← GeneralLinearGroup.val_det_apply, show GeneralLinearGroup.det (ρ g) = 1 from hg,
    Units.val_one]

/-- **A determinant that is not a cube root of unity.** Let `K` be algebraically closed, and
suppose that `(tr ρ(g))² = (1 + det ρ(g))²` whenever `det ρ(g) ≠ 1`. If `det ρ(x)` is
not a cube root of unity for some `x`, then the kernel of `det ∘ ρ` fixes a line. -/
theorem hasInvariantLine_ker_det_of_pow_three_ne_one [IsAlgClosed K]
    (htrace : ∀ g, GeneralLinearGroup.det (ρ g) ≠ 1 →
      (ρ g : Matrix (Fin 2) (Fin 2) K).trace ^ 2 = (1 + (GeneralLinearGroup.det (ρ g) : K)) ^ 2)
    {x : G} (hx : GeneralLinearGroup.det (ρ x) ^ 3 ≠ 1) :
    (ρ.comp (GeneralLinearGroup.det.comp ρ).ker.subtype).HasInvariantLine := by
  obtain ⟨P, u, v, huv, hP⟩ :=
    exists_conj_comp_eq_diagGL htrace (fun h ↦ hx (by rw [h, one_pow]))
  have hδ : ((u : K) * v) ^ 3 ≠ 1 := by
    rw [← val_det_eq_of_conj_eq_diagGL hP, ← Units.val_pow_eq_pow_val, Ne, Units.val_eq_one]
    exact hx
  rw [← hasInvariantLine_conj_iff P]
  refine hasInvariantLine_of_forall_apply_one_one_eq fun h ↦ ?_
  obtain ⟨hX, h₁, h₂, h₃⟩ := trace_sq_entries (conj_trace_sq htrace P) hP
    (fun h ↦ hδ (by rw [h, one_pow]))
    (h := h.val) (by rw [(conj_trace_det P h.val).2]; exact det_eq_one_of_mem_ker h.property)
  exact (eq_of_trace_sq u.ne_zero v.ne_zero (Units.val_injective.ne huv) hδ hX h₁ h₂ h₃).symm

/-! ### The cube-root case -/

/-- In a subgroup `N` on which `σ` has determinant one and every element has one of the two
shapes of the cube-root case, if some element is traceless then every class of `N` in `PGL(2, K)`
has order at most two: the elements of the other shape are scalar. -/
private theorem mk_sq_eq_one_of_cubeRootShape (h2 : (2 : K) ≠ 0) {N : Subgroup G}
    (hdet : ∀ h ∈ N, (σ h : Matrix (Fin 2) (Fin 2) K).det = 1)
    (hshape : ∀ h ∈ N, CubeRootShape (σ h : Matrix (Fin 2) (Fin 2) K)) {h₀ : G} (hh₀ : h₀ ∈ N)
    (hT₁ : (σ h₀ : Matrix (Fin 2) (Fin 2) K) 1 1 = -(σ h₀ : Matrix (Fin 2) (Fin 2) K) 0 0)
    (hT₃ : 3 * (σ h₀ : Matrix (Fin 2) (Fin 2) K) 0 0 ^ 2 + 1 = 0) {g : G} (hg : g ∈ N) :
    ProjGenLinGroup.mk (σ g) ^ 2 = 1 := by
  have hmul {h h' : G} (hh : h ∈ N) (hh' : h' ∈ N) :
      CubeRootShape ((σ h : Matrix (Fin 2) (Fin 2) K) * (σ h' : Matrix (Fin 2) (Fin 2) K)) := by
    rw [← Units.val_mul, ← map_mul]
    exact hshape _ (mul_mem hh hh')
  rcases hshape g hg with ⟨hU, hU₁⟩ | ⟨hTg, -⟩
  · obtain ⟨h01, h10⟩ := off_diag_eq_zero_of_cubeRootShape h2 hT₁ hT₃ (hdet h₀ hh₀) hU hU₁
      (hdet g hg) (hmul hh₀ hg) (hmul hg hh₀)
    rw [ProjGenLinGroup.mk_eq_one.2 (GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.2
      ⟨(σ g : Matrix (Fin 2) (Fin 2) K) 0 0, ?_⟩), one_pow]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h01, h10, hU]
  · exact ProjGenLinGroup.mk_sq_eq_one_of_trace_eq_zero
      (by rw [trace_fin_two, hTg, add_neg_cancel])

/-- **A determinant that is a primitive cube root of unity.** Under the trace condition, if
`det ρ(x)` is a primitive cube root of unity and the kernel of `det ∘ ρ` fixes no line, then the
class in `PGL(2, K)` of each element of that kernel has order at most two. -/
private theorem mk_sq_eq_one_of_mem_ker_det [IsAlgClosed K] (h2 : (2 : K) ≠ 0)
    (htrace : ∀ g, GeneralLinearGroup.det (ρ g) ≠ 1 →
      (ρ g : Matrix (Fin 2) (Fin 2) K).trace ^ 2 = (1 + (GeneralLinearGroup.det (ρ g) : K)) ^ 2)
    {x : G} (hx : GeneralLinearGroup.det (ρ x) ≠ 1) (hx₃ : GeneralLinearGroup.det (ρ x) ^ 3 = 1)
    (hline : ¬ (ρ.comp (GeneralLinearGroup.det.comp ρ).ker.subtype).HasInvariantLine) {g : G}
    (hg : g ∈ (GeneralLinearGroup.det.comp ρ).ker) : ProjGenLinGroup.mk (ρ g) ^ 2 = 1 := by
  obtain ⟨P, u, v, huv, hP⟩ := exists_conj_comp_eq_diagGL htrace hx
  set σ := (MulAut.conj P : GL (Fin 2) K →* GL (Fin 2) K).comp ρ with hσ
  have hδ₁ : (u : K) * v ≠ 1 := by
    rw [← val_det_eq_of_conj_eq_diagGL hP, Ne, Units.val_eq_one]
    exact hx
  have hδ : ((u : K) * v) ^ 2 + u * v + 1 = 0 := by
    have h3 : ((u : K) * v) ^ 3 = 1 := by
      rw [← val_det_eq_of_conj_eq_diagGL hP, ← Units.val_pow_eq_pow_val, hx₃, Units.val_one]
    have h0 : ((u : K) * v - 1) * (((u : K) * v) ^ 2 + u * v + 1) = 0 := by
      linear_combination h3
    exact (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hδ₁)
  have hdet (h : G) (hh : h ∈ (GeneralLinearGroup.det.comp ρ).ker) :
      (σ h : Matrix (Fin 2) (Fin 2) K).det = 1 := by
    rw [(conj_trace_det P h).2]
    exact det_eq_one_of_mem_ker hh
  -- Every element of the kernel has one of the two shapes in the diagonalizing basis.
  have hshape (h : G) (hh : h ∈ (GeneralLinearGroup.det.comp ρ).ker) :
      CubeRootShape (σ h : Matrix (Fin 2) (Fin 2) K) := by
    obtain ⟨hX, h₁, h₂, -⟩ := trace_sq_entries (conj_trace_sq htrace P) hP hδ₁ (hdet h hh)
    exact eq_or_eq_neg_of_trace_sq u.ne_zero v.ne_zero (Units.val_injective.ne huv) hδ hX h₁ h₂
  by_cases hT : ∃ h ∈ (GeneralLinearGroup.det.comp ρ).ker,
      (σ h : Matrix (Fin 2) (Fin 2) K) 1 1 = -(σ h : Matrix (Fin 2) (Fin 2) K) 0 0 ∧
        3 * (σ h : Matrix (Fin 2) (Fin 2) K) 0 0 ^ 2 + 1 = 0
  · -- Some element is traceless, so every class has order at most two.
    obtain ⟨h₀, hh₀, hT₁, hT₃⟩ := hT
    have hσg := mk_sq_eq_one_of_cubeRootShape h2 hdet hshape hh₀ hT₁ hT₃ hg
    have hconj : ProjGenLinGroup.mk (σ g) =
        MulAut.conj (ProjGenLinGroup.mk P) (ProjGenLinGroup.mk (ρ g)) := by
      simp [hσ, MulAut.conj_apply]
    rwa [hconj, ← map_pow, MulEquiv.map_eq_one_iff] at hσg
  · -- Otherwise every element has equal diagonal entries, and the kernel fixes a line.
    refine absurd ?_ hline
    rw [← hasInvariantLine_conj_iff P]
    refine hasInvariantLine_of_forall_apply_one_one_eq fun h ↦ ?_
    rcases hshape h.val h.property with ⟨hU, -⟩ | hTh
    · exact hU
    · exact absurd ⟨h.val, h.property, hTh⟩ hT

/-- **The Klein four projective image.** Under the trace condition, if every `det ρ(g)` is a cube
root of unity, some `det ρ(x)` is not `1`, and the kernel of `det ∘ ρ` fixes no line, then the
projective image of that kernel is a Klein four group. -/
theorem isKleinFour_projectiveImage_ker_det [IsAlgClosed K] (h2 : (2 : K) ≠ 0)
    (htrace : ∀ g, GeneralLinearGroup.det (ρ g) ≠ 1 →
      (ρ g : Matrix (Fin 2) (Fin 2) K).trace ^ 2 = (1 + (GeneralLinearGroup.det (ρ g) : K)) ^ 2)
    (hcube : ∀ g, GeneralLinearGroup.det (ρ g) ^ 3 = 1) {x : G}
    (hx : GeneralLinearGroup.det (ρ x) ≠ 1)
    (hline : ¬ (ρ.comp (GeneralLinearGroup.det.comp ρ).ker.subtype).HasInvariantLine) :
    IsKleinFour (ρ.comp (GeneralLinearGroup.det.comp ρ).ker.subtype).projectiveImage :=
  isKleinFour_projectiveImage_of_forall_mk_sq_eq_one h2
    (fun h ↦ mk_sq_eq_one_of_mem_ker_det h2 htrace hx (hcube x) hline h.property) hline

/-! ### The tetrahedral projective image -/

/-- **Cubes are scalar off the determinant kernel.** If `det ρ(g)` is a primitive cube root of
unity `d` and `(tr ρ(g))² = (1 + d)²`, then Cayley–Hamilton gives
`ρ(g) ^ 3 = ((tr ρ(g))² - d) ρ(g) - d tr ρ(g) = -d tr ρ(g)`, a scalar. -/
private theorem mk_pow_three_eq_one
    (htrace : ∀ g, GeneralLinearGroup.det (ρ g) ≠ 1 →
      (ρ g : Matrix (Fin 2) (Fin 2) K).trace ^ 2 = (1 + (GeneralLinearGroup.det (ρ g) : K)) ^ 2)
    {g : G} (hg : GeneralLinearGroup.det (ρ g) ≠ 1) (hg₃ : GeneralLinearGroup.det (ρ g) ^ 3 = 1) :
    ProjGenLinGroup.mk (ρ g) ^ 3 = 1 := by
  set M := (ρ g : Matrix (Fin 2) (Fin 2) K)
  have hd : M.det ^ 2 + M.det + 1 = 0 := by
    have h3 : M.det ^ 3 = 1 := by
      rw [← GeneralLinearGroup.val_det_apply, ← Units.val_pow_eq_pow_val, hg₃, Units.val_one]
    have h1 : M.det - 1 ≠ 0 := by
      rw [sub_ne_zero, ← GeneralLinearGroup.val_det_apply, Ne, Units.val_eq_one]
      exact hg
    exact (mul_eq_zero.1 (by linear_combination h3 : (M.det - 1) * (M.det ^ 2 + M.det + 1) = 0))
      |>.resolve_left h1
  have htr : M.trace ^ 2 = (1 + M.det) ^ 2 := by
    rw [htrace g hg, GeneralLinearGroup.val_det_apply]
  have hM3 : M ^ 3 = (M.trace ^ 2 - M.det) • M - (M.trace * M.det) • 1 := by
    rw [pow_succ, sq_eq_trace_smul_sub_det_smul_one_fin_two, sub_mul, smul_mul_assoc,
      smul_mul_assoc, one_mul, ← sq, sq_eq_trace_smul_sub_det_smul_one_fin_two]
    module
  have hcoeff : M.trace ^ 2 - M.det = 0 := by linear_combination htr + hd
  rw [← map_pow, ProjGenLinGroup.mk_eq_one, GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
  refine ⟨-(M.trace * M.det), ?_⟩
  rw [Units.val_pow_eq_pow_val, hM3, hcoeff, zero_smul, zero_sub, Matrix.scalar_apply,
    ← neg_smul, smul_one_eq_diagonal]

/-- If every determinant is a cube root of unity and `det ρ(x) ≠ 1`, then each `det ρ(g)` is `1`,
`det ρ(x)` or `det ρ(x) ^ 2`. -/
private theorem det_eq_one_or_eq_or_eq_sq (hcube : ∀ g, GeneralLinearGroup.det (ρ g) ^ 3 = 1)
    {x : G} (hx : GeneralLinearGroup.det (ρ x) ≠ 1) (g : G) :
    GeneralLinearGroup.det (ρ g) = 1 ∨ GeneralLinearGroup.det (ρ g) = GeneralLinearGroup.det (ρ x) ∨
      GeneralLinearGroup.det (ρ g) = GeneralLinearGroup.det (ρ x) ^ 2 := by
  set y := GeneralLinearGroup.det (ρ g)
  set δ := GeneralLinearGroup.det (ρ x)
  have hy : (y : K) ^ 3 = 1 := by rw [← Units.val_pow_eq_pow_val, hcube g, Units.val_one]
  have hδ₃ : (δ : K) ^ 3 = 1 := by rw [← Units.val_pow_eq_pow_val, hcube x, Units.val_one]
  have hδ : (δ : K) ^ 2 + δ + 1 = 0 := by
    have h1 : (δ : K) - 1 ≠ 0 := by rw [sub_ne_zero, Ne, Units.val_eq_one]; exact hx
    exact (mul_eq_zero.1 (by linear_combination hδ₃ : ((δ : K) - 1) * ((δ : K) ^ 2 + δ + 1) = 0))
      |>.resolve_left h1
  have h0 : ((y : K) - 1) * ((y : K) - δ) * ((y : K) - (δ : K) ^ 2) = 0 := by
    linear_combination hy - hδ₃ - (y : K) ^ 2 * hδ + (δ : K) * y * hδ
  rcases mul_eq_zero.1 h0 with h0 | h0
  · rcases mul_eq_zero.1 h0 with h0 | h0
    · exact Or.inl (Units.ext (sub_eq_zero.1 h0))
    · exact Or.inr (Or.inl (Units.ext (sub_eq_zero.1 h0)))
  · exact Or.inr (Or.inr (Units.ext (by rw [Units.val_pow_eq_pow_val]; exact sub_eq_zero.1 h0)))

/-- If every determinant is a cube root of unity and `det ρ(x) ≠ 1`, the determinant has image of
order three. -/
theorem natCard_range_det_eq_three (hcube : ∀ g, GeneralLinearGroup.det (ρ g) ^ 3 = 1) {x : G}
    (hx : GeneralLinearGroup.det (ρ x) ≠ 1) :
    Nat.card (GeneralLinearGroup.det.comp ρ).range = 3 := by
  have hrange : (GeneralLinearGroup.det.comp ρ).range =
      Subgroup.zpowers (GeneralLinearGroup.det (ρ x)) := by
    ext y
    constructor
    · rintro ⟨g, rfl⟩
      rcases det_eq_one_or_eq_or_eq_sq hcube hx g with h | h | h
      exacts [⟨0, by simp [h]⟩, ⟨1, by simp [h]⟩, ⟨2, by simp [h]⟩]
    · rintro ⟨k, rfl⟩
      exact ⟨x ^ k, by simp⟩
  rw [hrange, Nat.card_zpowers, orderOf_eq_prime (hcube x) hx]

/-- Under the trace condition, `ρ(x)` is not scalar when `det ρ(x) ≠ 1`. -/
private theorem mk_ne_one_of_det_ne_one
    (htrace : ∀ g, GeneralLinearGroup.det (ρ g) ≠ 1 →
      (ρ g : Matrix (Fin 2) (Fin 2) K).trace ^ 2 = (1 + (GeneralLinearGroup.det (ρ g) : K)) ^ 2)
    {x : G} (hx : GeneralLinearGroup.det (ρ x) ≠ 1) : ProjGenLinGroup.mk (ρ x) ≠ 1 := by
  have hx' : (ρ x : Matrix (Fin 2) (Fin 2) K).det ≠ 1 := fun h ↦ hx (Units.ext (by
    rw [GeneralLinearGroup.val_det_apply, h, Units.val_one]))
  rw [Ne, ProjGenLinGroup.mk_eq_one, GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
  exact not_mem_range_scalar_of_trace_sq hx' (trace_sq_of_det_ne_one htrace hx')

/-- In the cube-root case, the class `b` of `ρ(x)` commutes with no nontrivial class `a` of the
determinant kernel: otherwise `(b a) ^ 3 = a ^ 3 = a`, while `b a` is the class of `ρ(x h)`, whose
cube is trivial. -/
private theorem mk_conj_ne
    (htrace : ∀ g, GeneralLinearGroup.det (ρ g) ≠ 1 →
      (ρ g : Matrix (Fin 2) (Fin 2) K).trace ^ 2 = (1 + (GeneralLinearGroup.det (ρ g) : K)) ^ 2)
    (hcube : ∀ g, GeneralLinearGroup.det (ρ g) ^ 3 = 1) {x : G}
    (hx : GeneralLinearGroup.det (ρ x) ≠ 1) {h : G} (hh : h ∈ (GeneralLinearGroup.det.comp ρ).ker)
    (hsq : ProjGenLinGroup.mk (ρ h) ^ 2 = 1) (h₁ : ProjGenLinGroup.mk (ρ h) ≠ 1) :
    ProjGenLinGroup.mk (ρ (x * h * x⁻¹)) ≠ ProjGenLinGroup.mk (ρ h) := by
  intro he
  rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, mul_inv_eq_iff_eq_mul] at he
  have hxh : GeneralLinearGroup.det (ρ (x * h)) ≠ 1 := by
    rwa [map_mul, map_mul, show GeneralLinearGroup.det (ρ h) = 1 from hh, mul_one]
  have h3 := mk_pow_three_eq_one htrace hxh (hcube _)
  rw [map_mul, map_mul, Commute.mul_pow he, mk_pow_three_eq_one htrace hx (hcube x), one_mul,
    pow_succ, hsq, one_mul] at h3
  exact h₁ h3

/-- If the determinant kernel has Klein four projective image, containing the nontrivial class `a`
of `ρ(h₀)` and its conjugate `b a b⁻¹` by the class `b` of `ρ(x)`, distinct from `a`, then every
class of the kernel lies in the subgroup generated by `a` and `b`. -/
private theorem mk_mem_closure_of_mem_ker
    [IsKleinFour (ρ.comp (GeneralLinearGroup.det.comp ρ).ker.subtype).projectiveImage] {x h₀ : G}
    (hh₀ : h₀ ∈ (GeneralLinearGroup.det.comp ρ).ker) (h₁ : ProjGenLinGroup.mk (ρ h₀) ≠ 1)
    (hne : ProjGenLinGroup.mk (ρ (x * h₀ * x⁻¹)) ≠ ProjGenLinGroup.mk (ρ h₀)) {h : G}
    (hh : h ∈ (GeneralLinearGroup.det.comp ρ).ker) :
    ProjGenLinGroup.mk (ρ h) ∈
      Subgroup.closure ({ProjGenLinGroup.mk (ρ h₀), ProjGenLinGroup.mk (ρ x)} : Set PGL(2, K)) := by
  set H := (GeneralLinearGroup.det.comp ρ).ker
  set S := Subgroup.closure ({ProjGenLinGroup.mk (ρ h₀), ProjGenLinGroup.mk (ρ x)} :
    Set PGL(2, K))
  have hconj : x * h₀ * x⁻¹ ∈ H := (GeneralLinearGroup.det.comp ρ).normal_ker.conj_mem h₀ hh₀ x
  have hh₀S : ProjGenLinGroup.mk (ρ h₀) ∈ S := Subgroup.subset_closure (by simp)
  have hconjS : ProjGenLinGroup.mk (ρ (x * h₀ * x⁻¹)) ∈ S := by
    rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv]
    exact S.mul_mem (S.mul_mem (Subgroup.subset_closure (by simp)) hh₀S)
      (S.inv_mem (Subgroup.subset_closure (by simp)))
  -- In the Klein four group, every element is `1`, `A`, `A'` or `A * A'`.
  set A : (ρ.comp H.subtype).projectiveImage :=
    ⟨_, (ρ.comp H.subtype).mk_mem_projectiveImage ⟨h₀, hh₀⟩⟩
  set A' : (ρ.comp H.subtype).projectiveImage :=
    ⟨_, (ρ.comp H.subtype).mk_mem_projectiveImage ⟨x * h₀ * x⁻¹, hconj⟩⟩
  set C : (ρ.comp H.subtype).projectiveImage :=
    ⟨_, (ρ.comp H.subtype).mk_mem_projectiveImage ⟨h, hh⟩⟩
  have hA : A ≠ 1 := fun h ↦ h₁ (congrArg Subtype.val h)
  have hA' : A' ≠ 1 := by
    intro h1
    apply h₁
    have h1' : ProjGenLinGroup.mk (ρ (x * h₀ * x⁻¹)) = 1 := congrArg Subtype.val h1
    rwa [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, mul_inv_eq_one, mul_eq_left] at h1'
  have hAA' : A ≠ A' := fun h ↦ hne (congrArg Subtype.val h).symm
  by_cases hC₁ : C = 1
  · rw [show ProjGenLinGroup.mk (ρ h) = 1 from congrArg Subtype.val hC₁]
    exact S.one_mem
  by_cases hCA : C = A
  · rwa [show ProjGenLinGroup.mk (ρ h) = ProjGenLinGroup.mk (ρ h₀) from congrArg Subtype.val hCA]
  by_cases hCA' : C = A'
  · rwa [show ProjGenLinGroup.mk (ρ h) = ProjGenLinGroup.mk (ρ (x * h₀ * x⁻¹)) from
      congrArg Subtype.val hCA']
  rw [show ProjGenLinGroup.mk (ρ h) = ProjGenLinGroup.mk (ρ h₀) * ProjGenLinGroup.mk
      (ρ (x * h₀ * x⁻¹)) from
    congrArg Subtype.val (IsKleinFour.eq_mul_of_ne_all hA hA' hAA' hC₁ hCA hCA')]
  exact S.mul_mem hh₀S hconjS

/-- Under the hypotheses of `MonoidHom.mk_mem_closure_of_mem_ker`, if every determinant is a cube
root of unity, then every class of `ρ` lies in the subgroup generated by `a` and `b`: each `g` is
`h`, `x * h` or `x * x * h` with `h` in the determinant kernel. -/
private theorem mk_mem_closure (hcube : ∀ g, GeneralLinearGroup.det (ρ g) ^ 3 = 1)
    [IsKleinFour (ρ.comp (GeneralLinearGroup.det.comp ρ).ker.subtype).projectiveImage] {x h₀ : G}
    (hx : GeneralLinearGroup.det (ρ x) ≠ 1) (hh₀ : h₀ ∈ (GeneralLinearGroup.det.comp ρ).ker)
    (h₁ : ProjGenLinGroup.mk (ρ h₀) ≠ 1)
    (hne : ProjGenLinGroup.mk (ρ (x * h₀ * x⁻¹)) ≠ ProjGenLinGroup.mk (ρ h₀)) (g : G) :
    ProjGenLinGroup.mk (ρ g) ∈
      Subgroup.closure ({ProjGenLinGroup.mk (ρ h₀), ProjGenLinGroup.mk (ρ x)} : Set PGL(2, K)) := by
  set S := Subgroup.closure ({ProjGenLinGroup.mk (ρ h₀), ProjGenLinGroup.mk (ρ x)} :
    Set PGL(2, K))
  have hxS : ProjGenLinGroup.mk (ρ x) ∈ S := Subgroup.subset_closure (by simp)
  have hker {g' : G} : g' ∈ (GeneralLinearGroup.det.comp ρ).ker ↔
      GeneralLinearGroup.det (ρ g') = 1 := Iff.rfl
  rcases det_eq_one_or_eq_or_eq_sq hcube hx g with h1 | h1 | h1
  · exact mk_mem_closure_of_mem_ker hh₀ h₁ hne h1
  · have hmem : x⁻¹ * g ∈ (GeneralLinearGroup.det.comp ρ).ker := by
      rw [hker, map_mul, map_mul, map_inv, map_inv, h1, inv_mul_cancel]
    rw [show g = x * (x⁻¹ * g) by group, map_mul, map_mul]
    exact S.mul_mem hxS (mk_mem_closure_of_mem_ker hh₀ h₁ hne hmem)
  · have hmem : x⁻¹ * x⁻¹ * g ∈ (GeneralLinearGroup.det.comp ρ).ker := by
      rw [hker, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, h1, ← mul_inv, ← sq,
        inv_mul_cancel]
    rw [show g = x * x * (x⁻¹ * x⁻¹ * g) by group, map_mul, map_mul, map_mul, map_mul]
    exact S.mul_mem (S.mul_mem hxS hxS) (mk_mem_closure_of_mem_ker hh₀ h₁ hne hmem)

/-- **The tetrahedral projective image.** Suppose that `(tr ρ(g))² = (1 + det ρ(g))²` whenever
`det ρ(g) ≠ 1`, that every `det ρ(g)` is a cube root of unity, that `det ρ(x) ≠ 1`, and that the
kernel of `det ∘ ρ` has Klein four projective image. Then the projective image of `ρ` is
isomorphic to the alternating group `A₄`.

The class `b` of `ρ(x)` has order three, and `(b a) ^ 3 = 1` for every class `a` of the kernel,
by Cayley–Hamilton. Hence `b` commutes with no nontrivial class `a` of the kernel, the classes `a`
and `b a b⁻¹` generate the Klein four group, and `a` and `b` generate the projective image of `ρ`.
This projective image has order divisible by `4` and by `3`, and the relations
`a ^ 2 = b ^ 3 = (b a) ^ 3 = 1` make it a quotient of the triangle group `Δ(2, 3, 3) ≅ A₄`. -/
theorem nonempty_projectiveImage_mulEquiv_alternatingGroup
    (htrace : ∀ g, GeneralLinearGroup.det (ρ g) ≠ 1 →
      (ρ g : Matrix (Fin 2) (Fin 2) K).trace ^ 2 = (1 + (GeneralLinearGroup.det (ρ g) : K)) ^ 2)
    (hcube : ∀ g, GeneralLinearGroup.det (ρ g) ^ 3 = 1) {x : G}
    (hx : GeneralLinearGroup.det (ρ x) ≠ 1)
    [IsKleinFour (ρ.comp (GeneralLinearGroup.det.comp ρ).ker.subtype).projectiveImage] :
    Nonempty (ρ.projectiveImage ≃* alternatingGroup (Fin 4)) := by
  set H := (GeneralLinearGroup.det.comp ρ).ker
  set V := (ρ.comp H.subtype).projectiveImage
  -- A nontrivial class `a` of the kernel; it squares to one.
  have : Finite V := Nat.finite_of_card_ne_zero (by rw [IsKleinFour.card_four]; norm_num)
  have : Nontrivial V :=
    Finite.one_lt_card_iff_nontrivial.1 (by rw [IsKleinFour.card_four]; norm_num)
  obtain ⟨⟨a₀, ha₀⟩, ha₀₁⟩ := exists_ne (1 : V)
  obtain ⟨⟨h₀, hh₀⟩, rfl⟩ := (ρ.comp H.subtype).mem_projectiveImage.1 ha₀
  have h₁ : ProjGenLinGroup.mk (ρ h₀) ≠ 1 := fun h ↦ ha₀₁ (Subtype.ext h)
  have hsq : ProjGenLinGroup.mk (ρ h₀) ^ 2 = 1 := by
    have := congrArg Subtype.val (IsKleinFour.mul_self (⟨_, ha₀⟩ : V))
    rwa [Subgroup.coe_mul, Subgroup.coe_one, ← sq] at this
  -- The projective image is generated by `a` and the class `b` of `ρ(x)`.
  have hgen : ρ.projectiveImage = Subgroup.closure
      ({ProjGenLinGroup.mk (ρ h₀), ProjGenLinGroup.mk (ρ x)} : Set PGL(2, K)) := by
    refine le_antisymm (fun y hy ↦ ?_) (Subgroup.closure_le _ |>.2 ?_)
    · obtain ⟨g, rfl⟩ := ρ.mem_projectiveImage.1 hy
      exact mk_mem_closure hcube hx hh₀ h₁ (mk_conj_ne htrace hcube hx hh₀ hsq h₁) g
    · rintro _ (rfl | rfl)
      exacts [ρ.mk_mem_projectiveImage h₀, ρ.mk_mem_projectiveImage x]
  have hb : ProjGenLinGroup.mk (ρ x) ^ 3 = 1 := mk_pow_three_eq_one htrace hx (hcube x)
  have hba : (ProjGenLinGroup.mk (ρ x) * ProjGenLinGroup.mk (ρ h₀)) ^ 3 = 1 := by
    rw [← map_mul, ← map_mul]
    refine mk_pow_three_eq_one htrace ?_ (hcube _)
    rwa [map_mul, map_mul, show GeneralLinearGroup.det (ρ h₀) = 1 from hh₀, mul_one]
  -- Its order is divisible by `4`, the order of `V`, and by `3`, the order of `b`.
  have h12 : 12 ∣ Nat.card ρ.projectiveImage := by
    refine (show 12 = 4 * 3 from rfl) ▸ Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) ?_ ?_
    · rw [← IsKleinFour.card_four (G := V)]
      exact Subgroup.card_dvd_of_le (ρ.projectiveImage_comp_le H.subtype)
    · have hb' : (⟨_, ρ.mk_mem_projectiveImage x⟩ : ρ.projectiveImage) ^ 3 = 1 := Subtype.ext hb
      exact orderOf_eq_prime hb' (fun h ↦ mk_ne_one_of_det_ne_one htrace hx
        (congrArg Subtype.val h)) ▸ orderOf_dvd_natCard _
  rw [hgen] at h12 ⊢
  obtain ⟨e⟩ := TauCeti.TriangleGroup.nonempty_closure_mulEquiv_alternatingGroup hsq hb hba h12
  exact ⟨e⟩

/-! ### The reducibility criterion -/

/-- **The determinant kernel fixes a line, except in the tetrahedral case** (Caraiani–Newton,
Lemma 5.6.5). Let `K` be an algebraically closed field with `2 ≠ 0` and `ρ : G →* GL₂(K)` a
representation whose determinant is not trivial, such that `(tr ρ(g))² = (1 + det ρ(g))²` whenever
`det ρ(g) ≠ 1`. Then the kernel of `det ∘ ρ` fixes a line, or else the determinant has image of
order three, the projective image of `ρ` is isomorphic to `A₄`, and the kernel of `det ∘ ρ` fixes
no line and has projective image isomorphic to `(ℤ/2)²`. -/
theorem hasInvariantLine_ker_det_or_tetrahedral [IsAlgClosed K] (h2 : (2 : K) ≠ 0)
    (hd : ∃ g, GeneralLinearGroup.det (ρ g) ≠ 1)
    (htrace : ∀ g, GeneralLinearGroup.det (ρ g) ≠ 1 →
      (ρ g : Matrix (Fin 2) (Fin 2) K).trace ^ 2 = (1 + (GeneralLinearGroup.det (ρ g) : K)) ^ 2) :
    (ρ.comp (GeneralLinearGroup.det.comp ρ).ker.subtype).HasInvariantLine ∨
      (Nat.card (GeneralLinearGroup.det.comp ρ).range = 3 ∧
        Nonempty (ρ.projectiveImage ≃* alternatingGroup (Fin 4)) ∧
        ¬ (ρ.comp (GeneralLinearGroup.det.comp ρ).ker.subtype).HasInvariantLine ∧
        Nonempty ((ρ.comp (GeneralLinearGroup.det.comp ρ).ker.subtype).projectiveImage ≃*
          Multiplicative (ZMod 2 × ZMod 2))) := by
  by_cases hline : (ρ.comp (GeneralLinearGroup.det.comp ρ).ker.subtype).HasInvariantLine
  · exact Or.inl hline
  have hcube : ∀ g, GeneralLinearGroup.det (ρ g) ^ 3 = 1 := by
    by_contra! h
    obtain ⟨g, hg⟩ := h
    exact hline (hasInvariantLine_ker_det_of_pow_three_ne_one htrace hg)
  obtain ⟨x, hx⟩ := hd
  have := isKleinFour_projectiveImage_ker_det h2 htrace hcube hx hline
  exact Or.inr ⟨natCard_range_det_eq_three hcube hx,
    nonempty_projectiveImage_mulEquiv_alternatingGroup htrace hcube hx, hline,
    IsKleinFour.nonempty_mulEquiv⟩

end MonoidHom
