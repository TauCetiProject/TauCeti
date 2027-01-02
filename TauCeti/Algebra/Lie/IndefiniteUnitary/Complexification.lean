/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Basic
public import Mathlib.Algebra.Lie.Classical
public import TauCeti.Algebra.Lie.IndefiniteUnitary
public import TauCeti.LinearAlgebra.Complex.RealForm
import TauCeti.Algebra.Lie.Unitary.Complexification
import TauCeti.LinearAlgebra.Matrix.Trace.Hermitian

/-!
# The complexification of `𝔰𝔲(p, q)`

Every trace-zero complex matrix is uniquely `A + i B` with `A, B ∈ 𝔰𝔲(p, q)`. Thus the trace-zero
complex matrices `𝔰𝔩` form the complexification of the real Lie algebra `𝔰𝔲(p, q)`. Moreover, a
complex matrix commuting with every element of `𝔰𝔲(p, q)` is scalar.

## Main definitions

* `TauCeti.specialIndefiniteUnitaryIncl`: the inclusion of `𝔰𝔲(p, q)` into `𝔰𝔩`.

## Main results

* `TauCeti.existsUnique_add_I_smul_specialIndefiniteUnitaryLieAlgebra` and
  `TauCeti.isBaseChange_specialIndefiniteUnitaryIncl`: `𝔰𝔩 = 𝔰𝔲(p, q) ⊗_ℝ ℂ`.
* `TauCeti.mem_range_scalar_of_forall_mem_specialIndefiniteUnitaryLieAlgebra_commute`: the
  centralizer of `𝔰𝔲(p, q)` consists of the scalar matrices.

## References

* W. M. Goldman, *Complex Hyperbolic Geometry*, Oxford Mathematical Monographs, Oxford University
  Press (1999), Chapter 3.
* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Birkhäuser, 2002, Chapter VI.
-/

public section

noncomputable section

open Matrix LieAlgebra.Orthogonal LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

local notation "𝐉" => indefiniteDiagonal p q ℂ

/-! ### The complexification of `𝔰𝔲(p, q)` -/

/-- The unitary part of a trace-zero matrix with respect to the indefinite diagonal matrix lies in
`𝔰𝔲(p, q)`. -/
theorem unitaryLiePart_mem_specialIndefiniteUnitaryLieAlgebra
    {X : Matrix (p ⊕ q) (p ⊕ q) ℂ} (hX : X.trace = 0) :
    (unitaryLiePart (J := 𝐉) isHermitian_indefiniteDiagonal.eq
      indefiniteDiagonal_mul_indefiniteDiagonal X : Matrix (p ⊕ q) (p ⊕ q) ℂ) ∈
        specialIndefiniteUnitaryLieAlgebra p q := by
  refine mem_specialIndefiniteUnitaryLieAlgebra_iff.mpr ⟨?_, ?_⟩
  · rw [indefiniteUnitaryLieAlgebra_def]
    exact (unitaryLiePart _ _ X).property
  · rw [coe_unitaryLiePart, trace_smul, trace_sub,
      trace_mul_conjTranspose_mul indefiniteDiagonal_mul_indefiniteDiagonal, hX, star_zero,
    sub_zero, smul_zero]

/-- Every trace-zero complex matrix is uniquely `A + i B` with `A, B ∈ 𝔰𝔲(p, q)`. -/
theorem existsUnique_add_I_smul_specialIndefiniteUnitaryLieAlgebra
    {X : Matrix (p ⊕ q) (p ⊕ q) ℂ} (hX : X.trace = 0) :
    ∃! AB : specialIndefiniteUnitaryLieAlgebra p q × specialIndefiniteUnitaryLieAlgebra p q,
      X = (AB.1 : Matrix (p ⊕ q) (p ⊕ q) ℂ) + Complex.I • (AB.2 : Matrix (p ⊕ q) (p ⊕ q) ℂ) := by
  have hJ : (𝐉)ᴴ = 𝐉 := isHermitian_indefiniteDiagonal.eq
  have hJJ : 𝐉 * 𝐉 = 1 := indefiniteDiagonal_mul_indefiniteDiagonal
  have hXI : ((-Complex.I) • X).trace = 0 := by rw [trace_smul, hX, smul_zero]
  refine ⟨(⟨_, unitaryLiePart_mem_specialIndefiniteUnitaryLieAlgebra hX⟩,
    ⟨_, unitaryLiePart_mem_specialIndefiniteUnitaryLieAlgebra hXI⟩),
    eq_unitaryLiePart_add_I_smul hJ hJJ X, ?_⟩
  rintro ⟨A, B⟩ hAB
  have hle (Y : specialIndefiniteUnitaryLieAlgebra p q) :
      (Y : Matrix (p ⊕ q) (p ⊕ q) ℂ) ∈ Matrix.unitaryLieAlgebraOf 𝐉 := by
    rw [← indefiniteUnitaryLieAlgebra_def]
    exact specialIndefiniteUnitaryLieAlgebra_le Y.property
  -- Uniqueness is the uniqueness half of the complexification of the unitary Lie algebra.
  have hu := ((LinearMap.isBaseChange_complex_iff _).1
    (Matrix.isBaseChange_unitaryLieAlgebraOf hJ hJJ) X).unique
      (y₁ := ((⟨A, hle A⟩ : Matrix.unitaryLieAlgebraOf 𝐉),
        (⟨B, hle B⟩ : Matrix.unitaryLieAlgebraOf 𝐉)))
      (y₂ := (unitaryLiePart hJ hJJ X, unitaryLiePart hJ hJJ (-Complex.I • X)))
      (by simpa using hAB.symm)
      (by simpa using (eq_unitaryLiePart_add_I_smul hJ hJJ X).symm)
  exact Prod.ext
    (Subtype.ext (congrArg (fun P : Matrix.unitaryLieAlgebraOf 𝐉 × Matrix.unitaryLieAlgebraOf 𝐉 ↦
      (P.1 : Matrix (p ⊕ q) (p ⊕ q) ℂ)) hu))
    (Subtype.ext (congrArg (fun P : Matrix.unitaryLieAlgebraOf 𝐉 × Matrix.unitaryLieAlgebraOf 𝐉 ↦
      (P.2 : Matrix (p ⊕ q) (p ⊕ q) ℂ)) hu))

variable (p q) in
/-- The inclusion of the real Lie algebra `𝔰𝔲(p, q)` into the complex Lie algebra of trace-zero
matrices. -/
def specialIndefiniteUnitaryIncl :
    specialIndefiniteUnitaryLieAlgebra p q →ₗ[ℝ] sl (p ⊕ q) ℂ where
  toFun X := ⟨X, mem_sl_iff.mpr (mem_specialIndefiniteUnitaryLieAlgebra_iff.mp X.property).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The inclusion of `𝔰𝔲(p, q)` into `𝔰𝔩` does not change the underlying matrix. -/
@[simp]
theorem coe_specialIndefiniteUnitaryIncl (X : specialIndefiniteUnitaryLieAlgebra p q) :
    (specialIndefiniteUnitaryIncl p q X : Matrix (p ⊕ q) (p ⊕ q) ℂ) = X :=
  (rfl)

/-- The inclusion of `𝔰𝔲(p, q)` into `𝔰𝔩` preserves Lie brackets. -/
@[simp]
theorem specialIndefiniteUnitaryIncl_lie (X Y : specialIndefiniteUnitaryLieAlgebra p q) :
    specialIndefiniteUnitaryIncl p q ⁅X, Y⁆ =
      ⁅specialIndefiniteUnitaryIncl p q X, specialIndefiniteUnitaryIncl p q Y⁆ := by
  apply Subtype.ext
  simp only [coe_specialIndefiniteUnitaryIncl, LieSubalgebra.coe_bracket]

/-- The range of the inclusion of `𝔰𝔲(p, q)` into `𝔰𝔩` consists of the trace-zero matrices that
lie in `𝔲(p, q)`. -/
theorem mem_range_specialIndefiniteUnitaryIncl {X : sl (p ⊕ q) ℂ} :
    X ∈ LinearMap.range (specialIndefiniteUnitaryIncl p q) ↔
      (X : Matrix (p ⊕ q) (p ⊕ q) ℂ) ∈ indefiniteUnitaryLieAlgebra p q := by
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨Y, rfl⟩
    exact specialIndefiniteUnitaryLieAlgebra_le Y.property
  · intro h
    exact ⟨⟨X, mem_specialIndefiniteUnitaryLieAlgebra_iff.mpr ⟨h, mem_sl_iff.mp X.property⟩⟩, rfl⟩

/-- The inclusion of `𝔰𝔲(p, q)` into `𝔰𝔩` is injective. -/
theorem specialIndefiniteUnitaryIncl_injective :
    Function.Injective (specialIndefiniteUnitaryIncl p q) := by
  intro X Y h
  apply Subtype.ext
  simpa only [coe_specialIndefiniteUnitaryIncl] using
    congrArg (fun Z : sl (p ⊕ q) ℂ ↦ (Z : Matrix (p ⊕ q) (p ⊕ q) ℂ)) h

/-- **`𝔰𝔩` is the complexification of `𝔰𝔲(p, q)`.** -/
theorem isBaseChange_specialIndefiniteUnitaryIncl :
    IsBaseChange ℂ (specialIndefiniteUnitaryIncl p q) := by
  refine (LinearMap.isBaseChange_complex_iff _).2 fun X ↦ ?_
  obtain ⟨AB, hAB, hu⟩ :=
    existsUnique_add_I_smul_specialIndefiniteUnitaryLieAlgebra (p := p) (q := q)
      (mem_sl_iff.mp X.property)
  refine ⟨AB, ?_, fun Y hY ↦ hu Y ?_⟩
  · apply Subtype.ext
    push_cast
    simpa only [coe_specialIndefiniteUnitaryIncl] using hAB.symm
  · have h := congrArg (fun Z : sl (p ⊕ q) ℂ ↦ (Z : Matrix (p ⊕ q) (p ⊕ q) ℂ)) hY
    push_cast at h
    simpa only [coe_specialIndefiniteUnitaryIncl] using h.symm

/-- **The centralizer of `𝔰𝔲(p, q)` in the complex matrices consists of the scalars.** -/
theorem mem_range_scalar_of_forall_mem_specialIndefiniteUnitaryLieAlgebra_commute
    {M : Matrix (p ⊕ q) (p ⊕ q) ℂ}
    (h : ∀ X ∈ specialIndefiniteUnitaryLieAlgebra p q, Commute X M) :
    M ∈ Set.range (Matrix.scalar (p ⊕ q)) := by
  refine mem_range_scalar_of_commute_single fun i j hij ↦ ?_
  have ht : (Matrix.single i j (1 : ℂ) : Matrix (p ⊕ q) (p ⊕ q) ℂ).trace = 0 :=
    trace_single_eq_of_ne _ _ _ hij
  obtain ⟨⟨A, B⟩, hAB, -⟩ :=
    existsUnique_add_I_smul_specialIndefiniteUnitaryLieAlgebra (p := p) (q := q) ht
  dsimp only at hAB ⊢
  rw [hAB]
  exact (h _ A.property).add_left ((h _ B.property).smul_left _)

end TauCeti

end
