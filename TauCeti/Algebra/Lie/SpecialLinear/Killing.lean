/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.TraceForm
public import TauCeti.Algebra.Lie.GeneralLinear.Basic
public import TauCeti.Algebra.Lie.Killing.DualBasis

import TauCeti.Algebra.Lie.GeneralLinear.Finrank
import TauCeti.Algebra.Lie.GeneralLinear.Killing
import TauCeti.LinearAlgebra.Trace.Exact

/-!
# The Killing form of the special linear Lie algebra

The Killing form of `sl n R` is

`κ(X, Y) = 2 n trace (X * Y)`,

where `n` is the cardinality of the index type, over every commutative ring `R`.

When `n` is empty, `sl n R` is trivial and both sides vanish. When `n` is nonempty,
`0 → sl n R → gl n R --trace--> R → 0` is a short exact sequence of finite free `R`-modules
whose outer maps commute with `ad X ∘ ad Y` on `sl n R`, `ad X ∘ ad Y` on `gl n R`, and `0` on
`R` (since commutators are trace-free). Additivity of the trace along this short exact sequence
(`LinearMap.trace_eq_add_of_exact`) reduces `killingForm R (sl n R)` to `Matrix.killingForm_apply`,
where the trace-squared term vanishes on trace-free matrices.

## Main results

* `LieAlgebra.SpecialLinear.killingForm_apply`: `κ(X, Y) = 2 n trace (X * Y)` on `sl n R`.
* `LieAlgebra.SpecialLinear.sum_apply_slProjection_single`: the contraction of a bilinear map
  against the projections of the matrix units is `2 n` times its contraction against a basis and
  its Killing dual.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §§1.2 and 5.
* A. W. Knapp, *Lie Groups Beyond an Introduction*, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter I (the Killing forms of the classical Lie algebras).
-/

public section

namespace LieAlgebra.SpecialLinear

open Matrix TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- **The Killing form of `sl n R`**: `κ(X, Y) = 2 n trace (X * Y)`, over any commutative
ring `R`. -/
theorem killingForm_apply (X Y : sl n R) :
    killingForm R (sl n R) X Y =
      2 * Fintype.card n * ((X : Matrix n n R) * (Y : Matrix n n R)).trace := by
  rcases isEmpty_or_nonempty n with hn | ⟨⟨i₀⟩⟩
  · have := hn
    have hX : X = 0 := Subtype.ext (Subsingleton.elim _ _)
    simp [hX]
  · let i : sl n R →ₗ[R] Matrix n n R := (sl n R).incl.toLinearMap
    let π : Matrix n n R →ₗ[R] R := Matrix.traceLinearMap n R R
    have htrace_exact : Function.Exact i π := fun M ↦
      ⟨fun hM ↦ ⟨⟨M, mem_sl_iff.mpr hM⟩, rfl⟩,
       fun ⟨X, hX⟩ ↦ hX ▸ mem_sl_iff.mp X.property⟩
    have htrace_add := LinearMap.trace_eq_add_of_exact
      (i := i) (π := π)
      Subtype.val_injective
      (fun r ↦ ⟨Matrix.single i₀ i₀ r, by simp [π]⟩)
      htrace_exact
      (f := ad R (Matrix n n R) X ∘ₗ ad R (Matrix n n R) Y)
      (fN := ad R (sl n R) X ∘ₗ ad R (sl n R) Y)
      (fQ := 0)
      (LinearMap.ext fun Z ↦ by
        have hY : ad R (Matrix n n R) ↑Y (i Z) = i (ad R (sl n R) Y Z) :=
          LinearMap.congr_fun ((sl n R).ad_comp_incl_eq Y) Z
        have hX : ad R (Matrix n n R) ↑X (i (ad R (sl n R) Y Z)) =
            i (ad R (sl n R) X (ad R (sl n R) Y Z)) :=
          LinearMap.congr_fun ((sl n R).ad_comp_incl_eq X) (ad R (sl n R) Y Z)
        dsimp only [LinearMap.comp_apply]
        rw [hY, hX])
      (by
        ext M
        simp [π, LieAlgebra.matrix_trace_commutator_zero])
    have hK : killingForm R (Matrix n n R) X Y = killingForm R (sl n R) X Y := by
      simpa only [killingForm_apply_apply, map_zero, add_zero] using htrace_add
    rw [← hK, Matrix.killingForm_apply, mem_sl_iff.mp X.property,
      mem_sl_iff.mp Y.property]
    ring

/-- **The Casimir contraction of `sl n K` in matrix units.** If `Ēᵢⱼ` is the projection of the
matrix unit `Eᵢⱼ` to `sl n K` and `b'` is the basis dual to `b` under the Killing form, then
`∑ᵢⱼ f(Ēᵢⱼ, Ēⱼᵢ) = 2 n ∑ₖ f(bₖ, b'ₖ)` for every bilinear map `f`. -/
theorem sum_apply_slProjection_single {K W ι : Type*} [Field K] [Invertible (Fintype.card n : K)]
    [IsKilling K (sl n K)] [AddCommGroup W] [Module K W] [Fintype ι] [DecidableEq ι]
    (f : sl n K →ₗ[K] sl n K →ₗ[K] W) (b : Module.Basis ι K (sl n K)) :
    ∑ i, ∑ j, f (slProjection K n (Matrix.single i j 1)) (slProjection K n (Matrix.single j i 1)) =
      (2 * Fintype.card n : K) • ∑ k, f (b k) (killingDualBasis b k) := by
  have hb (k : ι) :
      b k = ∑ i, ∑ j, (b k : Matrix n n K) i j • slProjection K n (Matrix.single i j 1) := by
    conv_lhs => rw [← slProjection_coe (b k), matrix_eq_sum_single (b k : Matrix n n K)]
    simp only [map_sum, ← map_smul, smul_single, smul_eq_mul, mul_one]
  have hκ (k : ι) (i j : n) :
      killingForm K (sl n K) (slProjection K n (Matrix.single j i 1)) (b k) =
        2 * Fintype.card n * (b k : Matrix n n K) i j := by
    simp [killingForm_apply, sub_mul, Matrix.trace_single_mul, mem_sl_iff.mp (b k).property]
  calc _ = ∑ i, ∑ j, ∑ k, (2 * Fintype.card n * (b k : Matrix n n K) i j) •
          f (slProjection K n (Matrix.single i j 1)) (killingDualBasis b k) := by
        simp only [← hκ, LinearMap.sum_apply_smul_apply_dualBasis]
    _ = _ := by
        -- Expand the first argument `b k` in the projections of the matrix units.
        have hf (k : ι) := congrArg (f · (killingDualBasis b k)) (hb k)
        simp only [hf, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, mul_smul,
          Finset.smul_sum]
        rw [Finset.sum_comm (s := (Finset.univ : Finset ι))]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm

end LieAlgebra.SpecialLinear
