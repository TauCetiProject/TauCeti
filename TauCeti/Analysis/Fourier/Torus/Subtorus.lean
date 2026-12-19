/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.Subtorus
public import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Kronecker

/-!
# Fourier coefficients of Haar probability on a subtorus

The coefficient at a frequency is one if the transposed matrix kills the frequency
and zero otherwise.

## References

T. Tao, *Higher Order Fourier Analysis*, §1.1.1, Proposition 1.1.2 for character
orthogonality and §1.1.2, Exercise 1.1.22 for the parametrization of subtori.
-/

public section

open MeasureTheory UnitAddTorus Matrix

namespace TauCeti.Subtorus

variable {d : Type*} (S : Subtorus d) [Fintype d]

/-- The character at frequency `k` integrates to one on the annihilator and zero elsewhere. -/
theorem integral_mFourier_haar (k : d → ℤ) :
    ∫ x, mFourier k x ∂(S.haar : Measure _) = if S.Mᵀ *ᵥ k = 0 then 1 else 0 := by
  rw [coe_haar, integral_map S.measurable_toHom.aemeasurable
    (mFourier k).continuous.aestronglyMeasurable]
  simp_rw [toHom_apply, Matrix.mFourier_smulVecHom]
  exact UnitAddTorus.integral_mFourier _

/-- The annihilator of the image is the kernel of the transpose on integral frequencies. -/
theorem mFourier_eq_one_iff (k : d → ℤ) :
    (∀ x ∈ S.range, mFourier k x = 1) ↔ S.Mᵀ *ᵥ k = 0 := by
  have hp (x : UnitAddTorus (Fin S.n)) :
      mFourier k (S.toHom x) = mFourier (S.Mᵀ *ᵥ k) x := by
    rw [toHom_apply, Matrix.mFourier_smulVecHom]
  constructor
  · intro h
    have hc (x : UnitAddTorus (Fin S.n)) : mFourier (S.Mᵀ *ᵥ k) x = 1 :=
      (hp x).symm.trans (h _ (S.toHom_mem_range x))
    have hi := UnitAddTorus.integral_mFourier (S.Mᵀ *ᵥ k)
    by_contra hn
    simp [hc, hn] at hi
  · intro h y hy
    obtain ⟨x, rfl⟩ := S.mem_range.mp hy
    rw [hp, h, mFourier_zero, one_apply]

end TauCeti.Subtorus
