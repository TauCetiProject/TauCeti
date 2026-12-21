/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.QuasiReflection
import TauCeti.LinearAlgebra.Matrix.RowCol

/-!
# The orbit of the isotropic frame of a splitting

Let `K` be a field whose involution is not the identity, `A` a hermitian matrix on `n` and
`D = (k, l, ι)` an isotropic splitting of `A` along `p` (`TauCeti.IsotropicSplitting`). By Witt's
theorem, the unitary group `U(A)` acts transitively on the totally isotropic frames of rank `|p|`:
the `n × p` matrices `X` with linearly independent columns and `Xᴴ A X = 0` are exactly the
`g k`, `g ∈ U(A)`. For a splitting along one line (`p = Unit`) this says that the lines of `K^n`
spanned by a nonzero isotropic vector form one `U(A)`-orbit, that of the line of `k`, and the
stabiliser of that line is the parabolic subgroup of `D`.

## Main results

* `TauCeti.IsotropicSplitting.exists_mul_eq_k`: a totally isotropic frame `X` of rank `|p|` is
  `g⁻¹ k` for some `g ∈ U(A)`, that is `g X = k`.
* `TauCeti.IsotropicSplitting.orbit_k`: the `U(A)`-orbit of `k` is the set of totally isotropic
  frames of rank `|p|`.
* `TauCeti.IsotropicSplitting.orbit_kLine`: for `p = Unit`, the `U(A)`-orbit of the line of `k`
  (`TauCeti.IsotropicSplitting.kLine`) is the set of lines spanned by a nonzero isotropic vector.
* `TauCeti.IsotropicSplitting.stabilizer_kLine`: its stabiliser is the parabolic subgroup
  `TauCeti.IsotropicSplitting.parabolic`.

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

namespace Matrix.unitaryGroupOf

variable {K : Type*} [Field K] [StarRing K] {n : Type*} [Fintype n] [DecidableEq n]

/-- An element `g` of the unitary group maps the line spanned by `v` to the line spanned by
`g v`. -/
theorem smul_span_singleton {A : Matrix n n K} (g : unitaryGroupOf A) (v : n → K) :
    g • (K ∙ v) = K ∙ (((g : GL n K) : Matrix n n K) *ᵥ v) := by
  rw [Subgroup.smul_def, Units.smul_def, Submodule.smul_span, Set.smul_set_singleton]
  -- The matrix of `g` acts on vectors by `mulVec`, by definition of that action.
  rfl

end Matrix.unitaryGroupOf

namespace TauCeti.IsotropicSplitting

variable {K : Type*} [Field K] [StarRing K] {n n₀ p : Type*} [Fintype n] [DecidableEq n]
  [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p] {A : Matrix n n K}
  {A₀ : Matrix n₀ n₀ K} (D : IsotropicSplitting A A₀ p)

omit [DecidableEq n] in
/-- The columns of the frame `k` of a splitting are linearly independent: `kCoord` is a left
inverse of `k`. -/
theorem mulVec_k_injective : Function.Injective D.k.mulVec := fun v w h ↦ by
  simpa only [mulVec_mulVec, kCoord_mul_k, one_mulVec] using congrArg (D.kCoord *ᵥ ·) h

/-- **Witt's theorem for isotropic frames.** Over a field whose involution is not the identity, an
`n × p` matrix `X` with linearly independent columns and `Xᴴ A X = 0` is carried to the frame `k`
of the splitting by an element of the unitary group: `g X = k` for some `g ∈ U(A)`. -/
theorem exists_mul_eq_k (hσ : ∃ z : K, star z ≠ z) {X : Matrix n p K}
    (hX : Function.Injective X.mulVec) (hXX : Xᴴ * A * X = 0) :
    ∃ g : unitaryGroupOf A, ((g : GL n K) : Matrix n n K) * X = D.k := by
  have hdet : A.det ≠ 0 := ((isUnit_iff_isUnit_det A).1 D.isUnit).ne_zero
  obtain ⟨g, -, hg⟩ := unitaryGroupOf.exists_mem_mul_eq_of_conjTranspose_mul_mul_eq hσ
    D.isHermitian (Nondegenerate.of_det_ne_zero hdet).separatingLeft (G := ⊤)
    (fun _ _ _ ↦ Subgroup.mem_top _) hX D.mulVec_k_injective (by rw [hXX, D.gram_kk])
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
    refine ⟨fun v w h ↦ D.mulVec_k_injective ?_, ?_⟩
    · simpa only [mulVec_mulVec, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] using
        congrArg ((((g : GL n K)⁻¹ : GL n K) : Matrix n n K) *ᵥ ·) h
    · rw [conjTranspose_mul_mul_mul_of_star_mul_mul_eq hg, D.gram_kk]
  · rintro ⟨hX, hXX⟩
    obtain ⟨g, hg⟩ := D.exists_mul_eq_k hσ hX hXX
    refine ⟨g⁻¹, ?_⟩
    simp only [Subgroup.smul_def, GeneralLinearGroup.smul_def, ← hg, InvMemClass.coe_inv,
      ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

section Line

variable (D : IsotropicSplitting A A₀ Unit)

/-- **Witt's theorem for isotropic vectors.** Over a field whose involution is not the identity, a
nonzero vector `v` with `v* A v = 0` is carried to the vector `k` of a splitting along one line by
an element of the unitary group: `g v = k` for some `g ∈ U(A)`. -/
theorem exists_mulVec_eq_k_col (hσ : ∃ z : K, star z ≠ z) {v : n → K} (hv : v ≠ 0)
    (hvv : star v ⬝ᵥ A *ᵥ v = 0) :
    ∃ g : unitaryGroupOf A, ((g : GL n K) : Matrix n n K) *ᵥ v = D.k.col () := by
  obtain ⟨g, hg⟩ := D.exists_mul_eq_k hσ (X := replicateCol Unit v)
    (mulVec_injective_iff.2 <| linearIndependent_unique_iff.2 fun h ↦ hv <| funext fun i ↦ by
      simpa using congrFun h i)
    (by rw [conjTranspose_replicateCol_mul_mul_replicateCol, hvv, zero_smul])
  refine ⟨g, funext fun i ↦ ?_⟩
  simpa [Matrix.mul_apply, mulVec, dotProduct] using congrFun (congrFun hg i) ()

/-- The **line of the splitting** `D` along one line: the line of `K^n` spanned by the isotropic
vector `k`. -/
def kLine : Submodule K (n → K) := K ∙ D.k.col ()

omit [DecidableEq n] in
/-- The definition of `kLine`. -/
theorem kLine_def : D.kLine = K ∙ D.k.col () := (rfl)

/-- **The isotropic lines form one orbit.** Over a field whose involution is not the identity, the
orbit of the line of `k` under the unitary group `U(A)` is the set of lines spanned by a nonzero
vector `v` with `v* A v = 0`. -/
theorem orbit_kLine (hσ : ∃ z : K, star z ≠ z) :
    orbit (unitaryGroupOf A) D.kLine =
      {L | ∃ v : n → K, v ≠ 0 ∧ star v ⬝ᵥ A *ᵥ v = 0 ∧ L = K ∙ v} := by
  ext L
  constructor
  · rintro ⟨g, rfl⟩
    -- The column of the frame `g k` in the orbit of `k` spans `g • kLine`.
    have h_mem : g • D.k ∈ orbit (unitaryGroupOf A) D.k := mem_orbit _ _
    rw [D.orbit_k hσ] at h_mem
    have h_col : replicateCol Unit (((g : GL n K) : Matrix n n K) *ᵥ D.k.col ()) = g • D.k := by
      ext i ⟨⟩
      simp [Subgroup.smul_def, GeneralLinearGroup.smul_def, Matrix.mul_apply, mulVec, dotProduct]
    obtain ⟨hinj, hiso⟩ := h_mem
    rw [← h_col, conjTranspose_replicateCol_mul_mul_replicateCol, smul_eq_zero] at hiso
    rw [← h_col, mulVec_injective_iff, linearIndependent_unique_iff] at hinj
    refine ⟨_, fun h ↦ hinj (funext fun i ↦ by simpa using congrFun h i),
      hiso.resolve_right one_ne_zero, unitaryGroupOf.smul_span_singleton g _⟩
  · rintro ⟨v, hv, hvv, rfl⟩
    obtain ⟨g, hg⟩ := D.exists_mulVec_eq_k_col hσ hv hvv
    refine ⟨g⁻¹, ?_⟩
    dsimp only
    rw [kLine_def, ← hg, unitaryGroupOf.smul_span_singleton, mulVec_mulVec]
    simp [InvMemClass.coe_inv]

/-- **The stabiliser of the line of `k` is the parabolic subgroup.** An element `g` of the unitary
group maps the line of `k` to itself exactly when `g k = k a` for a unit `a`. -/
theorem stabilizer_kLine : stabilizer (unitaryGroupOf A) D.kLine = D.parabolic := by
  ext g
  rw [mem_stabilizer_iff, kLine_def, unitaryGroupOf.smul_span_singleton, mem_parabolic_iff, eq_comm,
    Submodule.span_singleton_eq_span_singleton]
  -- A `1 × 1` invertible matrix is a unit of `K`, its determinant.
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨GeneralLinearGroup.scalar Unit z, ?_⟩
    ext i ⟨⟩
    simpa [Matrix.mul_apply, mulVec, dotProduct, mul_comm, Units.smul_def] using
      (congrFun hz i).symm
  · rintro ⟨a, ha⟩
    refine ⟨GeneralLinearGroup.det a, funext fun i ↦ ?_⟩
    simpa [Matrix.mul_apply, mulVec, dotProduct, mul_comm, Units.smul_def,
      GeneralLinearGroup.val_det_apply, det_unique] using
      (congrFun (congrFun ha i) ()).symm

end Line

end TauCeti.IsotropicSplitting
