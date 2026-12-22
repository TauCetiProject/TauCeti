/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Measure.FrobeniusTrace
public import TauCeti.NumberTheory.Padics.Measure.RootTranslation
import TauCeti.RingTheory.PowerSeries.Frobenius.Roots

/-!
# Integral root averaging and descent

Let `ζ` be a primitive `p`-th root in the integers of `ℂ_p`. Sum the translates of an
integral series `F` over the `p` powers of `ζ`. The arguments may have nonzero constant
terms, so the translates use topological evaluation in the coefficientwise topology.

By `IsPrimitiveRoot.map_frobeniusSubst_trace_eq_sum_cyclotomicTranslate`, this sum
is the trace after Frobenius substitution and coefficient extension. By
`PowerSeries.trace_frobeniusAlgebra_eq_mul_psiSeries`, the trace is `p` times
`psiSeries p F`. The inclusion of `ℤ_p` into the integers of `ℂ_p` is injective, so
the sum determines this integral average uniquely before substitution.

## References

* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*,
  §3.5.3–3.5.5, equations (3-5), (3-6), and (3-9).
-/

public section

open PowerSeries TauCeti
open PadicComplex (integralCoefficientMap continuous_integralCoefficientMap
  isTopologicallyNilpotent_sub_one)
open scoped PowerSeries.WithPiTopology

namespace IsPrimitiveRoot

variable {p : ℕ} [Fact p.Prime] {ζ : 𝓞_ℂ_[p]}

/-- For a primitive `p`-th root `ζ`, summing over its `p` powers gives `p` times the
Frobenius substitution of the integral average after extending coefficients. -/
theorem sum_cyclotomicTranslate (hζ : IsPrimitiveRoot ζ p) (F : ℤ_[p]⟦X⟧) :
    ∑ i : Fin p, cyclotomicTranslate (continuous_integralCoefficientMap p)
        (isTopologicallyNilpotent_sub_one p ζ hζ.pow_eq_one) i F =
      (p : PowerSeries 𝓞_ℂ_[p]) * map (integralCoefficientMap p)
        ((psiSeries p F).subst ((1 + X) ^ p - 1)) := by
  rw [← hζ.map_frobeniusSubst_trace_eq_sum_cyclotomicTranslate
    PadicInt.isSMulRegular_natCast_p, trace_frobeniusAlgebra_eq_mul_psiSeries,
    map_mul, map_natCast, map_mul, map_natCast, frobeniusSubst_apply]

/-- Through the embedding of `ℤ_p` into the integers of `ℂ_p`, the sum over the `p`
powers of a primitive `p`-th root `ζ` determines the unique series `G = psiSeries p F`
before Frobenius substitution and multiplication by `p`. -/
theorem mul_map_subst_eq_sum_cyclotomicTranslate_iff (hζ : IsPrimitiveRoot ζ p)
    (F G : ℤ_[p]⟦X⟧) :
    (p : PowerSeries 𝓞_ℂ_[p]) * map (integralCoefficientMap p)
        (G.subst ((1 + X) ^ p - 1)) =
      ∑ i : Fin p, cyclotomicTranslate (continuous_integralCoefficientMap p)
        (isTopologicallyNilpotent_sub_one p ζ hζ.pow_eq_one) i F ↔
      G = psiSeries p F := by
  rw [hζ.sum_cyclotomicTranslate]
  have hp : (p : PowerSeries 𝓞_ℂ_[p]) ≠ 0 := by
    intro h
    have h' := congrArg (fun S : PowerSeries 𝓞_ℂ_[p] ↦ ((constantCoeff S : 𝓞_ℂ_[p]) : ℂ_[p])) h
    have : (p : ℂ_[p]) = 0 := by simpa using h'
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) this
  rw [mul_right_inj' hp, (PowerSeries.map_injective (integralCoefficientMap p)
    (PadicComplex.integralCoefficientMap_injective p)).eq_iff]
  constructor
  · intro h
    simpa only [psiSeries_phi] using congrArg (psiSeries p) h
  · rintro rfl
    rfl

-- The characterization provides an actual unique integral preimage, without dividing by `p`.
example (hζ : IsPrimitiveRoot ζ p) (F : ℤ_[p]⟦X⟧) :
    ∃! G : ℤ_[p]⟦X⟧, (p : PowerSeries 𝓞_ℂ_[p]) * map (integralCoefficientMap p)
        (G.subst ((1 + X) ^ p - 1)) =
      ∑ i : Fin p, cyclotomicTranslate (continuous_integralCoefficientMap p)
        (isTopologicallyNilpotent_sub_one p ζ hζ.pow_eq_one) i F := by
  simp_rw [hζ.mul_map_subst_eq_sum_cyclotomicTranslate_iff]
  exact existsUnique_eq

-- The series `(1 + X)⁻¹` has coefficients `(-1)^n`, which do not tend to zero.
-- Nevertheless its root average vanishes, since the atom at `-1` is supported on units.
example (hζ : IsPrimitiveRoot ζ p) :
    ∑ i : Fin p, cyclotomicTranslate (continuous_integralCoefficientMap p)
        (isTopologicallyNilpotent_sub_one p ζ hζ.pow_eq_one) i
      (binomialSeries ℤ_[p] (-1 : ℤ_[p])) = 0 := by
  have hu : ¬ (p : ℤ_[p]) ∣ -1 :=
    fun h ↦ PadicInt.p_nonunit (isUnit_of_dvd_unit h (by simp))
  rw [hζ.sum_cyclotomicTranslate, psiSeries_binomialSeries_of_not_dvd hu]
  simp only [PowerSeries.subst_zero, map_zero, mul_zero]

end IsPrimitiveRoot
