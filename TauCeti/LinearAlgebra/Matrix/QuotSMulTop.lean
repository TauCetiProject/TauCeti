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
  -- Both sides say that `(A - 1) *ᵥ v` lies in `r • Rⁿ` for every `v`.
  have hsub (v : n → R) : A *ᵥ v - v = (A - 1) *ᵥ v := by rw [sub_mulVec, one_mulVec]
  constructor
  · intro h i j
    have hj := LinearMap.congr_fun h (Submodule.Quotient.mk (Pi.single j 1))
    rw [QuotSMulTop.map_apply_mk, mulVecLin_apply, LinearMap.id_apply,
      Submodule.Quotient.eq, hsub, Submodule.mem_smul_pointwise_iff_exists] at hj
    obtain ⟨b, -, hb⟩ := hj
    refine ⟨b i, ?_⟩
    have hi := congrFun hb i
    rw [mulVec_single_one, Pi.smul_apply, smul_eq_mul, col_apply] at hi
    exact hi.symm
  · intro h
    choose B hB using h
    have hA : A - 1 = r • of B := by
      ext i j
      simp [hB i j]
    refine Submodule.linearMap_qext _ (LinearMap.ext fun v ↦ ?_)
    have hv := Submodule.smul_mem_pointwise_smul (of B *ᵥ v) r (⊤ : Submodule R (n → R)) trivial
    rw [← smul_mulVec, ← hA, ← hsub] at hv
    simpa [Submodule.Quotient.eq] using hv

/-- **An integral matrix acts trivially on `ℤⁿ ⧸ Nℤⁿ` exactly when it reduces to `1` modulo
`N`.** -/
theorem quotSMulTop_map_mulVecLin_eq_id_iff_map_eq_one (A : Matrix n n ℤ) (N : ℕ) :
    QuotSMulTop.map (N : ℤ) A.mulVecLin = LinearMap.id ↔
      A.map (Int.castRingHom (ZMod N)) = 1 := by
  rw [quotSMulTop_map_mulVecLin_eq_id_iff, ← Matrix.ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← sub_eq_zero (b := (1 : Matrix n n (ZMod N)) i j)]
  rcases eq_or_ne i j with rfl | hij <;> simp [*]

end Matrix
