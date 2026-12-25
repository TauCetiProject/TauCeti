/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.QuotSMulTop
import Mathlib.RingTheory.ZMod
import TauCeti.Algebra.Module.LinearMap.EndQuotient
import TauCeti.LinearAlgebra.Basis.ExtendedIdeal
import TauCeti.LinearAlgebra.Matrix.IdealEntries

/-!
# Matrices acting on `Rⁿ` modulo an element

Let `R` be a commutative ring, `r ∈ R` and `A` a square matrix over `R`. Multiplication by `A`
induces an endomorphism of `Rⁿ ⧸ rRⁿ` (Mathlib's `QuotSMulTop r`). This endomorphism is the
identity exactly when every entry of `A - 1` is divisible by `r`
(`Matrix.quotSMulTop_map_mulVecLin_eq_id_iff`). For `R = ℤ` and `r = N`, this says that an
integral matrix acts trivially on the lattice modulo `N` exactly when its reduction modulo `N` is
the identity (`Matrix.quotSMulTop_map_mulVecLin_eq_id_iff_map_eq_one`). This is how a principal
congruence subgroup is recognized from its action on `N`-torsion points, for instance on the
level-`N` structures of a family of complex tori.
-/

public section

open scoped Pointwise

namespace Matrix

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- **A matrix acts trivially on `Rⁿ ⧸ rRⁿ` exactly when it is congruent to `1` modulo `r`**:
multiplication by `A` induces the identity of `QuotSMulTop r (n → R)` if and only if `r` divides
every entry of `A - 1`. -/
theorem quotSMulTop_map_mulVecLin_eq_id_iff (A : Matrix n n R) (r : R) :
    QuotSMulTop.map r A.mulVecLin = LinearMap.id ↔ ∀ i j, r ∣ (A - 1) i j := by
  -- Up to `(r) • ⊤ = r • ⊤`, the reduction of `A` is `Ideal.endMapQ (Ideal.span {r})`.
  have h := QuotSMulTop.map_comp_quotEquivOfEq r A.mulVecLin
  rw [← Ideal.endMapQuot_eq_mapQSMulTop, Ideal.restrictScalars_endMapQuot] at h
  set e := Submodule.quotEquivOfEq _ _
    (Submodule.ideal_span_singleton_smul r (⊤ : Submodule R (n → R)))
  -- So the reduction of `A` is the conjugate of `Ideal.endMapQ` by `e`.
  rw [← LinearEquiv.eq_comp_toLinearMap_symm, ← LinearEquiv.conj_apply] at h
  rw [h, ← e.conj_id, e.conj.injective.eq_iff, ← Module.End.one_eq_id, Ideal.endMapQ_eq_one_iff,
    LinearMap.range_le_smul_top_iff_forall_toMatrix_mem (Pi.basisFun R n) (Pi.basisFun R n)]
  simp only [LinearMap.toMatrix_eq_toMatrix', map_sub, toMatrix'_mulVecLin,
    LinearMap.toMatrix'_one, Ideal.mem_span_singleton]

/-- **An integral matrix acts trivially on `ℤⁿ ⧸ Nℤⁿ` exactly when it reduces to `1` modulo
`N`.** -/
theorem quotSMulTop_map_mulVecLin_eq_id_iff_map_eq_one (A : Matrix n n ℤ) (N : ℕ) :
    QuotSMulTop.map (N : ℤ) A.mulVecLin = LinearMap.id ↔
      A.map (Int.castRingHom (ZMod N)) = 1 := by
  rw [quotSMulTop_map_mulVecLin_eq_id_iff]
  simp_rw [← Ideal.mem_span_singleton, ← ZMod.ker_intCastRingHom]
  refine (forall_mem_ker_iff_map_eq_zero (f := Int.castRingHom (ZMod N))).trans ?_
  rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_sub, map_one, sub_eq_zero]

end Matrix
