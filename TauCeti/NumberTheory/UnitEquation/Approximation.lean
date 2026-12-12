/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.Subspace.GeneralProd
public import TauCeti.NumberTheory.Height.SInteger

import TauCeti.NumberTheory.Height.Primitive

/-!
# The approximation product of an S-unit solution

For a tuple of S-units summing to one, use the coordinate forms and their sum at every infinite
place and every finite place of S. This is a system in general position
(`Module.Dual.isGeneralPosition_option_elim_sum_proj`). Its approximation product is exactly
`H(x) ^ (-card ι - 1)`, the bound for applying the Subspace Theorem with excess exponent one.
The S-unit product formula cancels the numerators. Outside S every coordinate has absolute value
one, so the product of the denominators over the chosen places is the corresponding power of the
projective height.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Chapter 7, §7.4.
-/

public section

open Finset Height IsDedekindDomain

namespace NumberField

variable {K ι : Type*} [Field K] [NumberField K] [Fintype ι]

/-- For S-units summing to one, the general approximation product of the coordinate forms and
their sum, over all infinite places and the finite places in `S`, equals the projective height
raised to `-card ι - 1`. -/
theorem generalProd_eq_rpow_of_sum_unit_eq_one [DecidableEq (FinitePlace K)]
    (S : Finset (HeightOneSpectrum (𝓞 K))) {x : ι → Kˣ}
    (hx : ∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K)
    (hsum : ∑ i, (x i : K) = 1) :
    generalProd univ (S.image FinitePlace.mk) id (fun _ ↦ univ)
      (fun _ (o : Option ι) ↦ o.elim (∑ i : ι, LinearMap.proj i) LinearMap.proj)
      (fun i ↦ (x i : K)) = mulHeight (fun i ↦ (x i : K)) ^ (-(Fintype.card ι : ℝ) - 1) := by
  set y : ι → K := fun i ↦ (x i : K)
  have hy_sum : ∑ i, y i = 1 := hsum
  have hy₀ : y ≠ 0 := fun h ↦ by simp [h] at hy_sum
  obtain ⟨i₀, -⟩ := Function.ne_iff.mp hy₀
  have : Nonempty ι := ⟨i₀⟩
  have hheight := mulHeight_eq_prod_of_forall_iSup_eq_one S hy₀ fun v hv ↦ by
    have hval (i : ι) : FinitePlace.mk v (y i) = 1 :=
      (Set.mem_unit_iff_finitePlace _ _).mp (hx i) v hv
    simp only [hval, ciSup_const]
  have hunit : ∏ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K :=
    Subgroup.prod_mem _ fun i _ ↦ hx i
  have hprod := prod_abs_eq_one_of_mem_unit S hunit
  have hcoe : ((∏ i, x i : Kˣ) : K) = ∏ i, y i := map_prod (Units.coeHom K) x univ
  simp only [hcoe, InfinitePlace.coe_apply, FinitePlace.coe_apply, map_prod] at hprod
  have hforms (v : AbsoluteValue K ℝ) :
      (∏ o : Option ι, v (o.elim (∑ i : ι, LinearMap.proj i)
        (LinearMap.proj (R := K)) y)) = ∏ i, v (y i) := by
    simp [Fintype.prod_option, LinearMap.sum_apply, hy_sum]
  have hexponent : -(Fintype.card ι : ℝ) - 1 = -((Fintype.card ι + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  -- Separate numerator and denominator at each place before multiplying over the places.
  rw [hexponent, Real.rpow_neg (mulHeight_pos _).le, Real.rpow_natCast]
  simp only [generalProd_def, id_eq, Algebra.algebraMap_self, RingHom.id_apply, prod_div_distrib,
    prod_const, card_univ, Fintype.card_option, hforms, div_pow, InfinitePlace.coe_apply,
    FinitePlace.coe_apply]
  simp only [prod_image FinitePlace.mk_injective.injOn, pow_right_comm _ (Fintype.card ι + 1),
    prod_pow, ← mul_div_mul_comm, ← mul_pow]
  simp only [InfinitePlace.coe_apply, FinitePlace.coe_apply] at hheight
  rw [← hheight, hprod, one_div]

end NumberField
