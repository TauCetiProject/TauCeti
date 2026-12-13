/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.AbsoluteValue.OnePoint
public import TauCeti.NumberTheory.DiophantineApproximation.Roth.NumberField
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Roth's theorem with targets at infinity

`NumberField.finite_setOf_prod_onePointApprox_le_const` allows any of the targets in
`NumberField.finite_setOf_prod_min_one_le` to be infinity. This is useful for imposing
conditions on denominators at finite places. The estimate allows an arbitrary constant
in front of the negative power of the height.

Choose a pole in the base field avoiding all the prescribed targets. Translation followed
by inversion sends every target to a finite point. Both the local factors and the height
increase by at most fixed factors, which can be absorbed by a slight decrease of the
exponent outside a set of bounded height.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, §6.2, (6.2.5).
-/

public section

open Finset Height

namespace NumberField

variable {K F : Type*} [Field K] [NumberField K] [Field F] [Algebra K F]
  (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
  (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)

private theorem exists_approxFactor_le_mul_onePointApprox (α : AbsoluteValue K ℝ → OnePoint F) :
    ∃ (c : K) (b : AbsoluteValue K ℝ → F) (D : ℝ), 0 < D ∧ ∀ β : K,
      ∏ a, approxFactor Sinf Sfin w b (β - c)⁻¹ a ≤ D *
        ((∏ v ∈ Sinf, (w v.val).onePointApprox (algebraMap K F β) (α v.val) ^ v.mult) *
          ∏ v ∈ Sfin, (w v.val).onePointApprox (algebraMap K F β) (α v.val)) := by
  let v := sPlaceAbsValue Sinf Sfin
  let m := sPlaceWeight Sinf Sfin
  have hi : Function.Injective (fun c : K ↦ (algebraMap K F c : OnePoint F)) :=
    OnePoint.coe_injective.comp (algebraMap K F).injective
  obtain ⟨c, hc⟩ := ((Set.finite_range (α ∘ v)).preimage hi.injOn).exists_notMem
  have havoid (a : Sinf ⊕ Sfin) : (algebraMap K F c : OnePoint F) ≠ α (v a) :=
    fun h ↦ hc ⟨a, h.symm⟩
  let b := fun u ↦ (α u).elim 0 fun z ↦ (z - algebraMap K F c)⁻¹
  choose C hC hbound using fun a ↦
    (w (v a)).exists_pos_forall_min_one_apply_sub_le_onePointApprox (havoid a)
  refine ⟨c, b, ∏ a, C a ^ m a, prod_pos (fun a _ ↦ pow_pos (hC a) _), fun β ↦ ?_⟩
  let f := fun u ↦ (w u).onePointApprox (algebraMap K F β) (α u)
  calc
    _ ≤ ∏ a, (C a * f (v a)) ^ m a := by
      refine prod_le_prod₀ (fun a _ ↦ approxFactor_nonneg w b _ a) fun a _ ↦ ?_
      have ha := pow_le_pow_left₀ (le_min zero_le_one (AbsoluteValue.nonneg _ _))
        (hbound a (algebraMap K F β)) (m a)
      cases a <;> simpa only [approxFactor_inl, approxFactor_inr, map_inv₀, map_sub,
        v, m, b, f, sPlaceAbsValue_inl, sPlaceAbsValue_inr, sPlaceWeight_inl, sPlaceWeight_inr,
        pow_one] using ha
    _ = (∏ a, C a ^ m a) * ∏ a, f (v a) ^ m a := by simp only [mul_pow, prod_mul_distrib]
    _ = _ := by
      rw [Fintype.prod_sum_type (fun a ↦ f (v a) ^ m a)]
      simp only [v, m, sPlaceAbsValue_inl, sPlaceAbsValue_inr, sPlaceWeight_inl,
        sPlaceWeight_inr, pow_one]
      rw [prod_coe_sort Sinf (fun u ↦ f u.val ^ u.mult), prod_coe_sort Sfin (fun u ↦ f u.val)]

variable [NumberField F]
  (hwInf : ∀ v ∈ Sinf, (w v.val).LiesOver v.val) (hwFin : ∀ v ∈ Sfin, (w v.val).LiesOver v.val)
  (α : AbsoluteValue K ℝ → OnePoint F) {κ : ℝ}

include hwInf hwFin

/-- **Roth's theorem with targets at infinity and a constant** (Bombieri–Gubler 6.2.5).
For `κ > 2` and any real `C`, only finitely many points of `K` have product of local
approximation factors at most `C * H(β) ^ (-κ)`, with height relative to `K`. -/
theorem finite_setOf_prod_onePointApprox_le_const (hκ : 2 < κ) (C : ℝ) :
    {β : K | (∏ v ∈ Sinf, (w v.val).onePointApprox (algebraMap K F β) (α v.val) ^ v.mult) *
        ∏ v ∈ Sfin, (w v.val).onePointApprox (algebraMap K F β) (α v.val) ≤
          C * mulHeight₁ β ^ (-κ)}.Finite := by
  obtain ⟨c, b, D, hD, hlocal⟩ := exists_approxFactor_le_mul_onePointApprox Sinf Sfin w α
  obtain ⟨r, hr, hrκ⟩ := exists_between hκ
  let A := 2 ^ totalWeight K * mulHeight₁ c
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.1
    (TauCeti.eventually_const_mul_rpow_le_rpow (neg_lt_neg hrκ) (D * C / A ^ (-r)))
  have hinj : Function.Injective (fun β : K ↦ (β - c)⁻¹) :=
    fun _ _ h ↦ sub_left_inj.mp (inv_injective h)
  have hfin := finite_setOf_prod_min_one_le Sinf Sfin w hwInf hwFin b hr
  simp_rw [← prod_approxFactor] at hfin
  refine ((finite_setOfPred_mulHeight₁_le K B).union (hfin.preimage hinj.injOn)).subset
    fun β hβ ↦ ?_
  rcases le_total (mulHeight₁ β) B with h | h
  · exact Or.inl h
  right
  have hheight : mulHeight₁ (β - c)⁻¹ ≤ A * mulHeight₁ β := by
    rw [mulHeight₁_inv, mul_right_comm (2 ^ totalWeight K) (mulHeight₁ c)]
    exact mulHeight₁_sub_le β c
  calc
    _ ≤ _ := hlocal β
    _ ≤ D * (C * mulHeight₁ β ^ (-κ)) := mul_le_mul_of_nonneg_left hβ hD.le
    _ = A ^ (-r) * (D * C / A ^ (-r) * mulHeight₁ β ^ (-κ)) := by
      have := Real.rpow_pos_of_pos hA (-r)
      field_simp
    _ ≤ A ^ (-r) * mulHeight₁ β ^ (-r) :=
      mul_le_mul_of_nonneg_left (hB _ h) (Real.rpow_nonneg hA.le _)
    _ = (A * mulHeight₁ β) ^ (-r) := (Real.mul_rpow hA.le (mulHeight₁_pos β).le).symm
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos (mulHeight₁_pos _) hheight (by linarith)

/-- **Roth's theorem with targets at infinity**. Each target may independently be finite
or infinite, including at the nonarchimedean places. -/
theorem finite_setOf_prod_onePointApprox_le (hκ : 2 < κ) :
    {β : K | (∏ v ∈ Sinf, (w v.val).onePointApprox (algebraMap K F β) (α v.val) ^ v.mult) *
        ∏ v ∈ Sfin, (w v.val).onePointApprox (algebraMap K F β) (α v.val) ≤
          mulHeight₁ β ^ (-κ)}.Finite := by
  simpa only [one_mul] using
    finite_setOf_prod_onePointApprox_le_const Sinf Sfin w hwInf hwFin α hκ 1

end NumberField
