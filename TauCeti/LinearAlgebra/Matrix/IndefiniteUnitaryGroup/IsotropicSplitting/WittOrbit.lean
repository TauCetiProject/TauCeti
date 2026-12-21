/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.QuasiReflection
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.RowCol
import TauCeti.LinearAlgebra.Span.Basic

/-!
# The orbit of the isotropic frame of a splitting

Let `K` be a field whose involution is not the identity, `A` a hermitian matrix on `n` and
`D = (k, l, ι)` an isotropic splitting of `A` along `p` (`TauCeti.IsotropicSplitting`). By Witt's
theorem, the unitary group `U(A)` acts transitively on the totally isotropic frames of rank `|p|`:
the `n × p` matrices `X` with linearly independent columns and `Xᴴ A X = 0` are exactly the
`g k`, `g ∈ U(A)`. Hence the spans of these frames form one `U(A)`-orbit, that of the span of
`k`; for a splitting along one line (`p = Unit`) this says that the lines of `K^n` spanned by a
nonzero isotropic vector form one `U(A)`-orbit, that of the line of `k`. For any `p` the
stabiliser of the span of `k` is the parabolic subgroup `P` of `D`. Together these identify the
set of isotropic lines with `U(A)/P`, so that a sum over isotropic lines, such as the one met in
unfolding the constant term of a theta integral, becomes a sum over `P \ U(A)`.

## Main results

* `TauCeti.IsotropicSplitting.exists_mul_eq_k`: a totally isotropic frame `X` of rank `|p|` is
  `g⁻¹ k` for some `g ∈ U(A)`, that is `g X = k`.
* `TauCeti.IsotropicSplitting.orbit_k`: the `U(A)`-orbit of `k` is the set of totally isotropic
  frames of rank `|p|`.
* `TauCeti.IsotropicSplitting.orbit_range_mulVecLin_k`: the `U(A)`-orbit of the span of the
  columns of `k` is the set of spans of totally isotropic frames of rank `|p|`.
* `TauCeti.IsotropicSplitting.orbit_kLine`: for `p = Unit`, the `U(A)`-orbit of the line of `k`
  (`TauCeti.IsotropicSplitting.kLine`) is the set of lines spanned by a nonzero isotropic vector.
* `TauCeti.IsotropicSplitting.stabilizer_range_mulVecLin_k`: the stabiliser of the span of `k` is
  the parabolic subgroup `TauCeti.IsotropicSplitting.parabolic`.
* `TauCeti.IsotropicSplitting.stabilizer_kLine`: for `p = Unit`, the stabiliser of the line of `k`
  is the parabolic subgroup.

## Attribution

Adapted from `New.Exchange.splittingLine`, `New.Exchange.mem_lineStabilizer_iff` and
`New.Exchange.splittingLine_mem_orbit` in `src/Lib/SiegelWeil/Tower/ConstantTerm.lean` of
leanprover-community/riemann-hypothesis at `bc0e48a9c6`
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended from
https://github.com/lsernau/grh-lean). There the line is that of an adelic splitting of a rational
hermitian space and Witt's theorem is applied to one vector; here the statements are over any field
with a nontrivial involution, for frames of any rank, and the transitivity on lines and the
stabiliser are stated as the orbit and the stabiliser of the line of `k`.

## References

E. Artin, *Geometric Algebra*, Interscience, 1957, Chapter III, Theorem 3.9 (Witt's theorem).
-/

public section

open Matrix MulAction Pointwise

namespace TauCeti.IsotropicSplitting

variable {K : Type*} [Field K] [StarRing K] {n n₀ p : Type*} [Fintype n] [DecidableEq n]
  [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p] {A : Matrix n n K}
  {A₀ : Matrix n₀ n₀ K} (D : IsotropicSplitting A A₀ p)

/-- An invertible matrix carries the frame `k` to a frame with linearly independent columns:
`kCoord g⁻¹` is a left inverse of `g k`. -/
private theorem mulVec_mul_k_injective (g : GL n K) :
    Function.Injective ((g : Matrix n n K) * D.k).mulVec :=
  mulVec_injective_of_mul_eq_one (L := D.kCoord * ((g⁻¹ : GL n K) : Matrix n n K)) <| by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (g : Matrix n n K), Units.inv_mul, Matrix.one_mul,
      kCoord_mul_k]

/-- **Witt's theorem for isotropic frames.** Over a field whose involution is not the identity, an
`n × p` matrix `X` with linearly independent columns and `Xᴴ A X = 0` is carried to the frame `k`
of the splitting by an element of the unitary group: `g X = k` for some `g ∈ U(A)`. -/
theorem exists_mul_eq_k (hσ : ∃ z : K, star z ≠ z) {X : Matrix n p K}
    (hX : Function.Injective X.mulVec) (hXX : Xᴴ * A * X = 0) :
    ∃ g : unitaryGroupOf A, ((g : GL n K) : Matrix n n K) * X = D.k := by
  have hdet : A.det ≠ 0 := ((isUnit_iff_isUnit_det A).1 D.isUnit).ne_zero
  obtain ⟨g, -, hg⟩ := unitaryGroupOf.exists_mem_mul_eq_of_conjTranspose_mul_mul_eq hσ
    D.isHermitian (Nondegenerate.of_det_ne_zero hdet).separatingLeft (G := ⊤)
    (fun _ _ _ ↦ Subgroup.mem_top _) hX (mulVec_injective_of_mul_eq_one D.kCoord_mul_k)
    (by rw [hXX, D.gram_kk])
  exact ⟨g, hg⟩

/-- **The totally isotropic frames form one orbit.** Over a field whose involution is not the
identity, the orbit of the frame `k` of the splitting under the unitary group `U(A)` is the set of
`n × p` matrices `X` with linearly independent columns and `Xᴴ A X = 0`. -/
theorem orbit_k (hσ : ∃ z : K, star z ≠ z) :
    orbit (unitaryGroupOf A) D.k =
      {X : Matrix n p K | Function.Injective X.mulVec ∧ Xᴴ * A * X = 0} := by
  ext X
  constructor
  · rintro ⟨g, rfl⟩
    have hg : star ((g : GL n K) : Matrix n n K) * A * ((g : GL n K) : Matrix n n K) = A :=
      mem_unitaryGroupOf_iff.1 g.property
    -- The action is left multiplication by the matrix of `g`, which is invertible and isometric.
    simp only [Subgroup.smul_def, GeneralLinearGroup.smul_def]
    exact ⟨D.mulVec_mul_k_injective g, by
      rw [conjTranspose_mul_mul_mul_of_star_mul_mul_eq hg, D.gram_kk]⟩
  · rintro ⟨hX, hXX⟩
    obtain ⟨g, hg⟩ := D.exists_mul_eq_k hσ hX hXX
    refine ⟨g⁻¹, ?_⟩
    simp only [Subgroup.smul_def, GeneralLinearGroup.smul_def, ← hg, InvMemClass.coe_inv,
      ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

omit [DecidableEq p] in
/-- An element `g` of the unitary group maps the span of the columns of `X` to the span of the
columns of `g X`. -/
private theorem smul_range_mulVecLin (g : unitaryGroupOf A) (X : Matrix n p K) :
    g • LinearMap.range X.mulVecLin =
      LinearMap.range (((g : GL n K) : Matrix n n K) * X).mulVecLin := by
  ext x
  simp [Submodule.mem_smul_pointwise_iff_exists, Subgroup.smul_def, Units.smul_def,
    mulVec_mulVec]

/-- **The totally isotropic subspaces spanned by frames of rank `|p|` form one orbit.** Over a
field whose involution is not the identity, the orbit of the span of the columns of `k` under the
unitary group `U(A)` is the set of spans of the columns of the `n × p` matrices `X` with linearly
independent columns and `Xᴴ A X = 0`. -/
theorem orbit_range_mulVecLin_k (hσ : ∃ z : K, star z ≠ z) :
    orbit (unitaryGroupOf A) (LinearMap.range D.k.mulVecLin) =
      {W | ∃ X : Matrix n p K, Function.Injective X.mulVec ∧ Xᴴ * A * X = 0 ∧
        W = LinearMap.range X.mulVecLin} := by
  ext W
  constructor
  · rintro ⟨g, rfl⟩
    have h : g • D.k ∈ orbit (unitaryGroupOf A) D.k := mem_orbit _ _
    rw [D.orbit_k hσ] at h
    exact ⟨g • D.k, h.1, h.2, smul_range_mulVecLin g D.k⟩
  · rintro ⟨X, hX, hXX, rfl⟩
    obtain ⟨g, rfl⟩ : X ∈ orbit (unitaryGroupOf A) D.k := by
      rw [D.orbit_k hσ]
      exact ⟨hX, hXX⟩
    exact ⟨g, smul_range_mulVecLin g D.k⟩

/-- **The stabiliser of the span of `k` is the parabolic subgroup.** An element `g` of the unitary
group maps the span of the columns of `k` to itself exactly when `g k = k a` for some
`a ∈ GL_p(K)`. -/
theorem stabilizer_range_mulVecLin_k :
    stabilizer (unitaryGroupOf A) (LinearMap.range D.k.mulVecLin) = D.parabolic := by
  ext g
  rw [mem_stabilizer_iff, smul_range_mulVecLin, mem_parabolic_iff]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := exists_mul_GL_eq_of_range_le (D.mulVec_mul_k_injective g) h.le
    exact ⟨a, ha.symm⟩
  · rintro ⟨a, ha⟩
    rw [ha, mulVecLin_mul, LinearMap.range_comp_of_range_eq_top]
    exact LinearMap.range_eq_top.2 <| mulVec_surjective_iff_isUnit.2 a.isUnit

section Line

variable (D : IsotropicSplitting A A₀ Unit)

/-- **Witt's theorem for isotropic vectors.** Over a field whose involution is not the identity, a
nonzero vector `v` with `v* A v = 0` is carried to the vector `k` of a splitting along one line by
an element of the unitary group: `g v = k` for some `g ∈ U(A)`. -/
theorem exists_mulVec_eq_k_col (hσ : ∃ z : K, star z ≠ z) {v : n → K} (hv : v ≠ 0)
    (hvv : star v ⬝ᵥ A *ᵥ v = 0) :
    ∃ g : unitaryGroupOf A, ((g : GL n K) : Matrix n n K) *ᵥ v = D.k.col () := by
  obtain ⟨g, hg⟩ := D.exists_mul_eq_k hσ (X := replicateCol Unit v)
    (mulVec_injective_iff.2 <| linearIndependent_unique_iff.2 hv)
    (by rw [conjTranspose_replicateCol_mul_mul_replicateCol, hvv, zero_smul])
  rw [← replicateCol_mulVec] at hg
  exact ⟨g, congrArg (·.col ()) hg⟩

/-- The **line of the splitting** `D` along one line: the line of `K^n` spanned by the isotropic
vector `k`. -/
def kLine : Submodule K (n → K) := K ∙ D.k.col ()

omit [DecidableEq n] in
/-- The definition of `kLine`. -/
theorem kLine_def : D.kLine = K ∙ D.k.col () := (rfl)

omit [DecidableEq n] in
/-- The vectors of the line of `k` are the multiples of `k`. -/
@[simp]
theorem mem_kLine_iff {v : n → K} : v ∈ D.kLine ↔ ∃ a : K, a • D.k.col () = v :=
  Submodule.mem_span_singleton

omit [DecidableEq n] in
/-- The vector `k` lies on its line. -/
theorem k_col_mem_kLine : D.k.col () ∈ D.kLine :=
  Submodule.mem_span_singleton_self _

/-- **The isotropic lines form one orbit.** Over a field whose involution is not the identity, the
orbit of the line of `k` under the unitary group `U(A)` is the set of lines spanned by a nonzero
vector `v` with `v* A v = 0`. -/
theorem orbit_kLine (hσ : ∃ z : K, star z ≠ z) :
    orbit (unitaryGroupOf A) D.kLine =
      {L | ∃ v : n → K, v ≠ 0 ∧ star v ⬝ᵥ A *ᵥ v = 0 ∧ L = K ∙ v} := by
  rw [show D.kLine = LinearMap.range D.k.mulVecLin by
    rw [range_mulVecLin, Set.range_unique, kLine_def], D.orbit_range_mulVecLin_k hσ]
  ext L
  constructor
  · rintro ⟨X, hX, hXX, rfl⟩
    -- An `n × Unit` matrix is the column of its only column.
    obtain ⟨v, rfl⟩ : ∃ v, replicateCol Unit v = X := ⟨X.col (), rfl⟩
    rw [mulVec_injective_iff, linearIndependent_unique_iff] at hX
    rw [conjTranspose_replicateCol_mul_mul_replicateCol, smul_eq_zero] at hXX
    exact ⟨v, hX, hXX.resolve_right one_ne_zero, by rw [range_mulVecLin, Set.range_unique]; rfl⟩
  · rintro ⟨v, hv, hvv, rfl⟩
    exact ⟨replicateCol Unit v, mulVec_injective_iff.2 <| linearIndependent_unique_iff.2 hv,
      by rw [conjTranspose_replicateCol_mul_mul_replicateCol, hvv, zero_smul],
      by rw [range_mulVecLin, Set.range_unique]; rfl⟩

/-- **The stabiliser of the line of `k` is the parabolic subgroup.** An element `g` of the unitary
group maps the line of `k` to itself exactly when `g k = k a` for a unit `a`. -/
theorem stabilizer_kLine : stabilizer (unitaryGroupOf A) D.kLine = D.parabolic := by
  rw [← D.stabilizer_range_mulVecLin_k, range_mulVecLin, Set.range_unique, kLine_def]

end Line

end TauCeti.IsotropicSplitting
