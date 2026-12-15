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
(`TauCeti.Module.Dual.isGeneralPosition_option_elim_sum_proj`). Its approximation product is exactly
`H(x) ^ (-card ι - 1)`, the bound for applying the Subspace Theorem with excess exponent one.
The S-unit product formula cancels the numerators. At every finite place outside `S`, each
coordinate has absolute value one, so the product of the denominators over the chosen places is the
corresponding power of the projective height.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Chapter 7, §7.4.
* J.-H. Evertse, [*Diophantine Approximation*, Chapter 8], proof of Lemma 8.15.

[*Diophantine Approximation*, Chapter 8]: https://pub.math.leidenuniv.nl/~evertsejh/dio19-8.pdf#page=16
-/

public section

open Finset Height IsDedekindDomain

namespace TauCeti.NumberField

open _root_.NumberField

variable {K ι : Type*} [Field K] [NumberField K] [Fintype ι]

/-- For S-units summing to one, the general approximation product of the coordinate forms and
their sum, over all infinite places and the finite places in `S`, equals the projective height
raised to `-card ι - 1`. -/
theorem generalProd_eq_mulHeight_rpow_of_sum_unit_eq_one
    (S : Finset (HeightOneSpectrum (𝓞 K))) {x : ι → Kˣ}
    (hx : ∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K)
    (hsum : ∑ i, (x i : K) = 1) :
    generalProd univ (S.map FinitePlace.equivHeightOneSpectrum.symm.toEmbedding) id (fun _ ↦ univ)
      (fun _ (o : Option ι) ↦ o.elim (∑ i : ι, LinearMap.proj i) LinearMap.proj)
      (fun i ↦ (x i : K)) = mulHeight (fun i ↦ (x i : K)) ^ (-(Fintype.card ι : ℝ) - 1) := by
  set y : ι → K := fun i ↦ (x i : K)
  have hy_sum : ∑ i, y i = 1 := hsum
  have hy₀ : y ≠ 0 := fun h ↦ by simp [h] at hy_sum
  obtain ⟨i₀, -⟩ := Function.ne_iff.mp hy₀
  have : Nonempty ι := ⟨i₀⟩
  let Sfin := S.map FinitePlace.equivHeightOneSpectrum.symm.toEmbedding
  have hheight : (∏ v : InfinitePlace K, (⨆ j, v (y j)) ^ v.mult) *
      (∏ v ∈ Sfin, ⨆ j, v (y j)) = mulHeight y := by
    symm
    simpa only [Sfin, prod_map, Equiv.toEmbedding_apply,
      FinitePlace.equivHeightOneSpectrum_symm_apply, ← FinitePlace.mk_apply] using
      mulHeight_eq_prod_of_forall_iSup_eq_one S hy₀ fun v hv ↦ by
        have hval (i : ι) : FinitePlace.mk v (y i) = 1 :=
          (Set.mem_unit_iff_finitePlace _ _).mp (hx i) v hv
        simp only [hval, ciSup_const]
  have hunit : ∏ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K :=
    Subgroup.prod_mem _ fun i _ ↦ hx i
  have hprod := prod_abs_eq_one_of_mem_unit S hunit
  let L : AbsoluteValue K ℝ → Option ι → Module.Dual K (ι → K) := fun _ o ↦
    o.elim (∑ i : ι, LinearMap.proj i) LinearMap.proj
  have hforms (v : AbsoluteValue K ℝ) : (∏ o, v (L v o y)) = ∏ i, v (y i) := by
    simp [L, Fintype.prod_option, LinearMap.sum_apply, hy_sum]
  have hnum : (∏ v : InfinitePlace K, (∏ o, v.val (L v.val o y)) ^ v.mult) *
      (∏ v ∈ Sfin, ∏ o, v.val (L v.val o y)) = 1 := by
    simp only [hforms]
    simp only [Sfin, prod_map, Equiv.toEmbedding_apply, ← FinitePlace.coe_apply,
      FinitePlace.equivHeightOneSpectrum_symm_apply, ← FinitePlace.mk_apply]
    simpa only [Units.coe_prod, InfinitePlace.coe_apply, FinitePlace.coe_apply, map_prod] using
      hprod
  calc
    generalProd univ Sfin id (fun _ ↦ univ) L y = 1 / mulHeight y ^ (Fintype.card ι + 1) := by
      apply (eq_div_iff (pow_ne_zero _ (mulHeight_pos y).ne')).2
      simpa only [id_eq, Algebra.algebraMap_self_apply, hnum, hheight, Fintype.card_option] using
        generalProd_univ_mul_prod_iSup_pow univ Sfin id L y
    _ = mulHeight y ^ (-(Fintype.card ι : ℝ) - 1) := by
      have hexponent : -(Fintype.card ι : ℝ) - 1 = -((Fintype.card ι + 1 : ℕ) : ℝ) := by
        push_cast
        ring
      rw [hexponent, Real.rpow_neg (mulHeight_pos y).le, Real.rpow_natCast, one_div]

end TauCeti.NumberField
