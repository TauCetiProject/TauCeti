/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.NilHecke.Restriction.Composition
public import TauCeti.Algebra.NilHecke.GradedSimple

/-!
# Graded composition layers of the last-strand restriction

Restrict the coinvariant module on `n + 1` strands to `NHₙ ⊗ NH₁`. The submodules
`xₙᵗ L` are homogeneous for the grading in which variables have degree two. Their successive
quotients therefore inherit gradings, and multiplication by `xₙᵗ` identifies the zeroth layer
with the `t`-th layer with degree `2t`, over a field and for `t ≤ n`.

Thus the ungraded composition series by powers of the last dot is a homogeneous composition
series. Read from socle to head, its factors are copies of the head with degrees raised by
`2n, 2(n-1), …, 0`. After normalizing `L(n + 1)` by the shift `-n(n+1)/2` and its head
`L(n) ⊠ L(1)` by `-n(n-1)/2`, these are the shifts `n, n-2, …, -n`.
The results here identify each graded layer with a shift of the zeroth layer; identifying
that layer with the normalized smaller coinvariant module is a separate comparison.

The homogeneity statements and the induced quotient gradings work over every commutative
ring. Only the bijectivity of the layer maps uses a field.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2 and Proposition 3.11.
-/

public section

noncomputable section

namespace TauCeti.NilHeckeAlgebra

open MvPolynomial PolynomialCoinvariant
open scoped TensorProduct

variable {R : Type*} [CommRing R] {n : ℕ}

variable (R n) in
/-- Multiplication by the `t`-th power of the last dot as an endomorphism of the
last-strand restriction of the coinvariant module. -/
def lastDotPowMap (t : ℕ) :
    Module.End (NilHeckeAlgebra R n ⊗[R] NilHeckeAlgebra R 1)
      (PolynomialCoinvariant R (Fin (n + 1))) where
  toFun q := mk R (Fin (n + 1)) (X (Fin.last n)) ^ t * q
  map_add' _ _ := mul_add _ _ _
  map_smul' z q := (smul_mk_X_last_pow_mul z t q).symm

/-- The last-dot power endomorphism multiplies coinvariant classes by `xₙᵗ`. -/
@[simp]
theorem lastDotPowMap_apply (t : ℕ) (q : PolynomialCoinvariant R (Fin (n + 1))) :
    lastDotPowMap R n t q = mk R (Fin (n + 1)) (X (Fin.last n)) ^ t * q := (rfl)

/-- The image of multiplication by `xₙᵗ` is the `t`-th term of the last-dot filtration. -/
@[simp]
theorem range_lastDotPowMap (t : ℕ) :
    LinearMap.range (lastDotPowMap R n t) = lastDotPowSubmodule R n t := by
  ext q
  simp only [LinearMap.mem_range, lastDotPowMap_apply, mem_lastDotPowSubmodule,
    Ideal.mem_span_singleton']
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, by rw [mul_comm, hc]⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, by rw [mul_comm, hc]⟩⟩

/-- Multiplication by `xₙᵗ` raises polynomial degree by `2t`. -/
theorem isHomogeneous_lastDotPowMap (t : ℕ) :
    LinearMap.IsHomogeneous (lastDotPowMap R n t) (coinvariantGrading R (n + 1)).piece
      (coinvariantGrading R (n + 1)).piece (2 * (t : ℤ)) := by
  have hx : LinearMap.IsHomogeneous
      (coinvariantRepresentation R (n + 1) (x (Fin.last n)))
      (coinvariantGrading R (n + 1)).piece (coinvariantGrading R (n + 1)).piece 2 := by
    rw [LinearMap.isHomogeneous_def]
    intro e q hq
    simpa only [vadd_eq_add, add_comm e, smul_eq_coinvariantRepresentation] using
      (coinvariantModule R (n + 1)).gradedSMul.smul_mem
        (x_mem_gradedPiece (R := R) (Fin.last n)) hq
  rw [LinearMap.isHomogeneous_def]
  intro e q hq
  have h := (hx.pow t).map_mem hq
  simpa only [coinvariantRepresentation_x, LinearMap.pow_mulLeft, nsmul_eq_mul,
    LinearMap.mulLeft_apply, mul_comm (t : ℤ), lastDotPowMap_apply] using h

/-- Every power of the last dot gives a homogeneous submodule of the restriction. -/
theorem isHomogeneous_lastDotPowSubmodule (t : ℕ) :
    DirectSum.SetLike.IsHomogeneous (coinvariantGrading R (n + 1)).piece
      (lastDotPowSubmodule R n t) := by
  rw [← range_lastDotPowMap]
  exact (isHomogeneous_lastDotPowMap t).isHomogeneous_range

variable (R n) in
/-- The grading inherited by `xₙᵗ L` from the coinvariant module. -/
def lastDotPowGrading (t : ℕ) : InternalGrading R (lastDotPowSubmodule R n t) ℤ :=
  (coinvariantGrading R (n + 1)).submodule _ (isHomogeneous_lastDotPowSubmodule t)

/-- Homogeneity in a last-dot submodule is homogeneity in the coinvariant module. -/
@[simp]
theorem mem_lastDotPowGrading_piece_iff {t : ℕ} {e : ℤ} {q : lastDotPowSubmodule R n t} :
    q ∈ (lastDotPowGrading R n t).piece e ↔
      q.val ∈ (coinvariantGrading R (n + 1)).piece e :=
  (coinvariantGrading R (n + 1)).mem_submodule_piece _ _

private theorem isHomogeneous_lastDotLayerRelations (t : ℕ) :
    DirectSum.SetLike.IsHomogeneous (lastDotPowGrading R n t).piece
      ((lastDotPowSubmodule R n (t + 1)).comap (lastDotPowSubmodule R n t).subtype) := by
  intro e q hq
  rw [Submodule.mem_comap, Submodule.coe_subtype]
  rw [lastDotPowGrading, InternalGrading.coe_decompose_submodule]
  exact isHomogeneous_lastDotPowSubmodule (R := R) (n := n) (t + 1) e hq

variable (R n) in
/-- The quotient grading on the composition layer `xₙᵗ L / xₙᵗ⁺¹ L`. -/
def lastDotLayerGrading (t : ℕ) : InternalGrading R (LastDotLayer R n t) ℤ :=
  (lastDotPowGrading R n t).quotient _ (isHomogeneous_lastDotLayerRelations t)

/-- A homogeneous layer class has a representative in the same degree of `xₙᵗ L`. -/
theorem mem_lastDotLayerGrading_piece_iff {t : ℕ} {e : ℤ} {q : LastDotLayer R n t} :
    q ∈ (lastDotLayerGrading R n t).piece e ↔
      ∃ p : lastDotPowSubmodule R n t,
        p.val ∈ (coinvariantGrading R (n + 1)).piece e ∧ Submodule.Quotient.mk p = q := by
  rw [lastDotLayerGrading, InternalGrading.mem_quotient_piece_iff]
  simp only [mem_lastDotPowGrading_piece_iff]

/-- The map from the head layer to the `t`-th layer has degree `2t`. -/
theorem isHomogeneous_lastDotLayerQuotientMap (t : ℕ) :
    LinearMap.IsHomogeneous (lastDotLayerQuotientMap R n t)
      (lastDotLayerGrading R n 0).piece (lastDotLayerGrading R n t).piece (2 * (t : ℤ)) := by
  rw [LinearMap.isHomogeneous_def]
  intro e q hq
  obtain ⟨p, hp, rfl⟩ := mem_lastDotLayerGrading_piece_iff.1 hq
  rw [lastDotLayerQuotientMap_mk]
  exact mem_lastDotLayerGrading_piece_iff.2
    ⟨_, (isHomogeneous_lastDotPowMap t).map_mem hp, rfl⟩

section Field

variable {K : Type*} [Field K]

/-- The composition-layer equivalence is homogeneous after raising the head's degrees by `2t`.
The target grading is reindexed by `e ↦ e + 2t`, so this is a degree-zero statement. -/
theorem isHomogeneous_lastDotLayerEquiv {t : ℕ} (ht : t ≤ n) :
    LinearMap.IsHomogeneous (lastDotLayerEquiv K n t ht).toLinearMap
      (lastDotLayerGrading K n 0).piece
      ((lastDotLayerGrading K n t).shift (2 * (t : ℤ))).piece 0 := by
  rw [lastDotLayerEquiv_toLinearMap, LinearMap.isHomogeneous_def]
  intro e q hq
  simpa only [add_zero, InternalGrading.shift_piece, lastDotLayerEquiv_apply] using
    (isHomogeneous_lastDotLayerQuotientMap t).map_mem hq

/-- Multiplication by `xₙᵗ` preserves and reflects homogeneous degrees, with shift `2t`. -/
@[simp]
theorem lastDotLayerQuotientMap_mem_piece_iff {t : ℕ} (ht : t ≤ n) (e : ℤ)
    (q : LastDotLayer K n 0) :
    lastDotLayerQuotientMap K n t q ∈ (lastDotLayerGrading K n t).piece (e + 2 * (t : ℤ)) ↔
      q ∈ (lastDotLayerGrading K n 0).piece e :=
  by simpa only [InternalGrading.shift_piece, lastDotLayerEquiv_apply] using
    (isHomogeneous_lastDotLayerEquiv ht).linearEquiv_mem_piece_iff e q

end Field

end TauCeti.NilHeckeAlgebra
