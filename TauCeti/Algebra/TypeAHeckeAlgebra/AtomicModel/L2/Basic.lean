/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.AtomicModel.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.SignedCheckedR.L2
public import TauCeti.Algebra.TypeAHeckeAlgebra.Star.Basic
import TauCeti.Algebra.Algebra.Basic
import TauCeti.Algebra.Star.SelfAdjoint

/-!
# The atomic tensor representation of the type-A Hecke algebra on `ℓ²`

Let `ι` be a linearly ordered alphabet whose letters are designated positive or negative by a
predicate `pos`, and let `q` be a unit of `𝕜 = ℝ` or `ℂ`. The rescaled signed checked R-matrices
`q⁻¹ • TauCeti.l2SignedCheckedR pos q` on adjacent strands satisfy the relations of the type-A
Hecke algebra on `ℓ²(Fin n → ι, 𝕜)`, so they give its representation
`TauCeti.TypeAHeckeAlgebra.l2SignedChecked pos q` by bounded operators. It extends the algebraic
representation `TauCeti.TypeAHeckeAlgebra.signedChecked pos q` on the finitely supported vectors.
For real `q` it is a star representation: the self-adjoint generators `T i` act by self-adjoint
operators. These are the operators of the atomic tensor models of the positive Markov traces on
the Hecke algebras, on countable alphabets of positive and negative letters.

## Main definitions

* `TauCeti.TypeAHeckeAlgebra.l2SignedChecked`: the representation of the type-A Hecke algebra on
  `ℓ²` by the rescaled operators on adjacent strands.

## Main results

* `TauCeti.TypeAHeckeAlgebra.l2SignedChecked_toLp`: the `ℓ²` representation extends the algebraic
  one.
* `TauCeti.TypeAHeckeAlgebra.inner_single_l2SignedChecked_single` identifies the matrix
  coefficients in the word basis with those of the algebraic representation.
* `TauCeti.TypeAHeckeAlgebra.l2SignedChecked_star`: for real `q` it is a star representation.

## References

* Yu. A. Neretin, *Some remarks on traces on the infinite-dimensional Iwahori–Hecke algebra*,
  arXiv:2101.02133, §§1.6–1.7 and §3.1, for the signed product model.
-/

public section

open Finsupp
open scoped lp InnerProductSpace

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [LinearOrder ι] (pos : ι → Prop) [DecidablePred pos]
  {n : ℕ}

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
    (fun i ↦ inv_smul_mul_self_of_mul_self q (l2SignedCheckedR_mul_self pos (q : 𝕜) _ _))
    (fun {i j} h ↦ ContinuousLinearMap.ext fun v ↦ by
      have hij : i ≠ j := by
        rintro rfl
        omega
      have hR := congr($(l2SignedCheckedR_braid pos (q : 𝕜) (BraidGroup.strand_ne_strandSucc i)
        (BraidGroup.strandSucc_ne_strandSucc hij) (BraidGroup.strand_ne_strandSucc_of_succ h)) v)
      simp only [mul_apply_eq_comp] at hR
      simp only [mul_apply_eq_comp, _root_.smul_apply, map_smul]
      rw [BraidGroup.strand_eq_strandSucc_of_succ h, hR])
    (fun h ↦ ContinuousLinearMap.ext fun v ↦ by
      have hR := congr($(l2SignedCheckedR_mul_comm pos (q : 𝕜)
        (BraidGroup.nodup_strand_strandSucc_strand_strandSucc (.inl h))) v)
      simp only [mul_apply_eq_comp] at hR
      simp only [mul_apply_eq_comp, _root_.smul_apply, map_smul, hR])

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
@[simp]
theorem l2SignedChecked_toLp (x : TypeAHeckeAlgebra 𝕜 q n) (f : (Fin n → ι) →₀ 𝕜) :
    l2SignedChecked pos q x (toLp 2 f) = toLp 2 (signedChecked pos q x f) := by
  have hx : x ∈ Algebra.adjoin 𝕜 (Set.range (T (n := n) q)) := by
    rw [adjoin_range_T]
    trivial
  induction hx using Algebra.adjoin_induction generalizing f with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    simp
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | add y z _ _ hy hz => simp only [map_add, _root_.add_apply, LinearMap.add_apply, hy, hz]
  | mul y z _ _ hy hz => simp only [map_mul, mul_apply_eq_comp, hy, hz]

/-- The matrix coefficients of the representation on `ℓ²` in the orthonormal basis of words are
those of the algebraic representation. -/
theorem inner_single_l2SignedChecked_single (x : TypeAHeckeAlgebra 𝕜 q n) (u w : Fin n → ι) :
    ⟪lp.single 2 u (1 : 𝕜), l2SignedChecked pos q x (lp.single 2 w 1)⟫_𝕜 =
      signedChecked pos q x (single w 1) u := by
  classical
  rw [lp.inner_single_left, ← toLp_single, l2SignedChecked_toLp, toLp_apply]
  simp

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
    have hinv : IsSelfAdjoint ((q⁻¹ : 𝕜ˣ) : 𝕜) := Units.isSelfAdjoint_coe_inv hq.out
    rw [star_T, l2SignedChecked_T,
      (hinv.smul (isSelfAdjoint_l2SignedCheckedR pos hq.out _ _)).star_eq]
  | algebraMap r => simp [← algebraMap_star_comm]
  | add y z _ _ hy hz =>
    simp only [star_add, map_add, hy, hz, ContinuousLinearMap.star_eq_adjoint]
  | mul y z _ _ hy hz => simp only [star_mul, map_mul, hy, hz]

end TypeAHeckeAlgebra

end TauCeti
