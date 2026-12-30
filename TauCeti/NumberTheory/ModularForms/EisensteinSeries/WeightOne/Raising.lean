/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightOne.Subspace
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Raising
import TauCeti.Analysis.Complex.Periodic.Basic
import TauCeti.Analysis.Fourier.ZMod
import Mathlib.Algebra.Divisibility.Prod

/-!
# Raised weight-one series as weighted series

For a residue weight `W` modulo `M`, the substitution `z ↦ t z` puts the first coordinate
on multiples of `t` and pulls the second back modulo `M`. At any level `N` divisible by
`t M` this gives a single weight for the raised form. In particular, the character series
with all allowed raising parameters can be compared in the same space of lattice weights.

We adapt the row transform of `sum_charWeight_mul_stdAddChar` and the double-series
reindexing of `hasSum_charE1MF` in `WeightOne/QExpansion.lean` to arbitrary weights.
In `hasSum_weightedE1_sub_valueAtInfty` the row index must be a
multiple of `t`, while `ZMod.dft_comp_natCast_val` forces the frequency to be a multiple
of `N / M`. The resulting identity leaves a constant difference, which vanishes by
modularity in weight one. There is no mass correction as in weight two.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, §4.8.
-/

public noncomputable section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane Complex ZMod CongruenceSubgroup
open scoped Real

namespace TauCeti.EisensteinSeries

variable {M N t : ℕ} [NeZero N]

private def rowSum [NeZero M] (W : (Fin 2 → ZMod M) → ℂ) (c k : ℕ) : ℂ :=
  ∑ j, (W ![(c : ZMod M), j] - W ![-(c : ZMod M), -j]) * stdAddChar ((k : ZMod M) * j)

private lemma rowSum_raisedWeight (h : t * M ∣ N) (W : (Fin 2 → ZMod M) → ℂ)
    (c k : ℕ) :
    haveI : NeZero M := NeZero.of_dvd (dvd_of_mul_left_dvd h)
    rowSum (fun a ↦ raisedWeight t W (castHom h (ZMod (t * M)) ∘ a)) c k =
      if t ∣ c ∧ N / M ∣ k then (N / M : ℕ) * rowSum W (c / t) (k / (N / M)) else 0 := by
  have : NeZero M := NeZero.of_dvd (dvd_of_mul_left_dvd h)
  let f : ZMod M → ℂ := fun j ↦ W ![((c / t : ℕ) : ZMod M), j] -
    W ![-((c / t : ℕ) : ZMod M), -j]
  have hr (j : ZMod N) :
      raisedWeight t W (castHom h (ZMod (t * M)) ∘ ![(c : ZMod N), j]) -
        raisedWeight t W (castHom h (ZMod (t * M)) ∘ ![-(c : ZMod N), -j]) =
      if t ∣ c then f (j.val : ZMod M) else 0 := by
    have hp := raisedWeight_castHom_pair h W c j.val
    have hn := raisedWeight_castHom_pair h W (-(c : ℤ)) (-(j.val : ℤ))
    simp only [Int.cast_neg, Int.cast_natCast, natCast_zmod_val, Int.dvd_neg,
      Int.natCast_dvd_natCast] at hp hn
    rw [hp, hn]
    split_ifs with hc
    · rw [Int.neg_ediv_of_dvd (Int.natCast_dvd_natCast.mpr hc), Int.cast_neg,
        ← Int.natCast_ediv, Int.cast_natCast]
    · exact sub_zero _
  unfold rowSum
  simp_rw [hr]
  by_cases hc : t ∣ c
  · have hd := dft_comp_natCast_val (dvd_of_mul_left_dvd h) f (-(k : ℤ))
    simp only [Int.dvd_neg, Int.natCast_dvd_natCast, Int.cast_neg, Int.cast_natCast,
      nsmul_eq_mul, dft_apply, smul_eq_mul, mul_neg, neg_neg] at hd
    simp only [hc, ↓reduceIte, true_and]
    by_cases hk : N / M ∣ k
    · rw [Int.neg_ediv_of_dvd (Int.natCast_dvd_natCast.mpr hk), ← Int.natCast_ediv] at hd
      simpa only [f, Int.cast_neg, Int.cast_natCast, mul_neg, neg_neg, mul_comm] using hd
    · simpa only [hk, ↓reduceIte, mul_comm] using hd
  · simp [hc]

private lemma weightedE1_raisedWeight_sub (h : t * M ∣ N) (W : (Fin 2 → ZMod M) → ℂ)
    (z : ℍ) :
    haveI : NeZero M := NeZero.of_dvd (dvd_of_mul_left_dvd h)
    haveI : NeZero t := NeZero.of_dvd (dvd_of_mul_right_dvd h)
    let V := fun a ↦ raisedWeight t W (castHom h (ZMod (t * M)) ∘ a)
    weightedE1 V z - valueAtInfty (weightedE1 V) =
      weightedE1 W (scaleGL t • z) - valueAtInfty (weightedE1 W) := by
  have : NeZero M := NeZero.of_dvd (dvd_of_mul_left_dvd h)
  have : NeZero t := NeZero.of_dvd (dvd_of_mul_right_dvd h)
  intro V
  set L := N / M with hLdef
  have hN : M * L = N := Nat.mul_div_cancel' (dvd_of_mul_left_dvd h)
  have hNC : (N : ℂ) = M * L := by exact_mod_cast hN.symm
  have hL : 0 < L := Nat.pos_of_ne_zero fun he ↦ NeZero.ne N (by rw [← hN, he, mul_zero])
  let T : ℕ+ := ⟨t, NeZero.pos t⟩
  let D : ℕ+ := ⟨L, hL⟩
  have hT : (T : ℕ) = t := rfl
  have hD : (D : ℕ) = L := rfl
  have hinj : Function.Injective fun p : ℕ+ × ℕ+ ↦ (T * p.1, D * p.2) :=
    mul_right_injective (T, D)
  have hs : HasSum (fun p : ℕ+ × ℕ+ ↦ -2 * π * I / N * rowSum V p.1 p.2 *
      cexp (2 * π * I * z / N) ^ ((p.1 : ℕ) * p.2))
      (weightedE1 V z - valueAtInfty (weightedE1 V)) :=
    hasSum_weightedE1_sub_valueAtInfty V z
  refine HasSum.unique ?_ (hasSum_weightedE1_sub_valueAtInfty W (scaleGL t • z))
  refine ((hinj.hasSum_iff fun x hx ↦ ?_).mpr hs).congr_fun fun p ↦ ?_
  · have hoff : ¬(t ∣ (x.1 : ℕ) ∧ N / M ∣ (x.2 : ℕ)) := by
      rintro ⟨hc, hk⟩
      obtain ⟨p, he⟩ : (T, D) ∣ x := prod_dvd_iff.mpr ⟨PNat.dvd_iff.mpr hc, PNat.dvd_iff.mpr hk⟩
      exact hx ⟨p, he.symm⟩
    simp only [V, rowSum_raisedWeight, ite_eq_right hoff, mul_zero, zero_mul]
  · have hp : cexp (2 * π * I * z / N) ^ ((t * p.1 : ℕ) * (L * p.2 : ℕ)) =
        cexp (2 * π * I * ↑(scaleGL t • z : ℍ) / M) ^ ((p.1 : ℕ) * p.2) := by
      have hq : Function.Periodic.qParam N z ^ (t * L) =
          Function.Periodic.qParam M (scaleGL t • z : ℍ) := by
        rw [mul_comm t L, pow_mul, ← hN, Nat.cast_mul, mul_comm (M : ℝ),
          Periodic.qParam_nat_mul_pow hL.ne', qParam_scaleGL_smul]
      rw [mul_mul_mul_comm, pow_mul]
      simpa only [Function.Periodic.qParam, Complex.ofReal_natCast] using
        congrArg (· ^ ((p.1 : ℕ) * p.2)) hq
    simp only [Function.comp_apply, PNat.mul_coe, hT, hD, ← hLdef, V, rowSum_raisedWeight,
      dvd_mul_right, and_self, ↓reduceIte, Nat.mul_div_cancel_left _ (NeZero.pos t),
      Nat.mul_div_cancel_left _ hL, hp]
    rw [hNC]
    unfold rowSum
    field_simp

/-- At any level divisible by `t M`, the pullback of the raised weight represents
the dilation `z ↦ E₁^W(t z)`, for arbitrary residue weights including those of nonzero mass. -/
theorem weightedE1_raisedWeight (h : t * M ∣ N) (W : (Fin 2 → ZMod M) → ℂ) (z : ℍ) :
    haveI : NeZero M := NeZero.of_dvd (dvd_of_mul_left_dvd h)
    haveI : NeZero t := NeZero.of_dvd (dvd_of_mul_right_dvd h)
    weightedE1 (fun a ↦ raisedWeight t W (castHom h (ZMod (t * M)) ∘ a)) z =
      weightedE1 W (scaleGL t • z) := by
  have : NeZero M := NeZero.of_dvd (dvd_of_mul_left_dvd h)
  have : NeZero t := NeZero.of_dvd (dvd_of_mul_right_dvd h)
  let V := fun a ↦ raisedWeight t W (castHom h (ZMod (t * M)) ∘ a)
  let g := ModularForm.levelRaise t (Gamma_map_le_conjAct_scaleGL_of_dvd h) (weightedE1MF W)
  have hc : ⇑(weightedE1MF V - g) =
      Function.const ℍ (valueAtInfty (weightedE1 V) - valueAtInfty (weightedE1 W)) := by
    funext w
    rw [FunLike.coe_sub, Pi.sub_apply, Function.const_apply, coe_weightedE1MF,
      ModularForm.levelRaise_apply, coe_weightedE1MF]
    exact sub_eq_sub_iff_sub_eq_sub.mp (weightedE1_raisedWeight_sub h W w)
  have he := ModularForm.eq_zero_of_eq_const hc one_ne_zero
  exact sub_eq_zero.mp ((sub_eq_sub_iff_sub_eq_sub.mp (weightedE1_raisedWeight_sub h W z)).trans he)

/-- The character series raised by `t` as a weighted lattice series modulo the ambient
level `N`. The first character weights the divided row and the inverse second character
weights the column. -/
theorem _root_.DirichletCharacter.coe_charE1MFRaise {u v : ℕ}
    (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)
    (h : t * (u * v) ∣ N) :
    ⇑(charE1MFRaise ψ φ t h) =
      weightedE1 (fun a ↦ raisedWeight t (charWeight (u * v) ψ φ)
        (castHom h (ZMod (t * (u * v))) ∘ a)) := by
  funext z
  rw [charE1MFRaise_apply, coe_charE1MF, weightedE1_raisedWeight]

/-- A linear combination of normalized weight-one character series of level `N`
is represented by a single residue weight modulo `N`. -/
theorem span_range_weightOneForm_le_comap_range_weightedE1MFₗ :
    Submodule.span ℂ (Set.range (CharIndex.weightOneForm (N := N))) ≤
      (LinearMap.range weightedE1MFₗ).comap
        (ModularForm.restrictₗ _ ℂ (Subgroup.map_mono (Gamma_le_Gamma1 N))) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, ModularForm.restrictₗ_apply, LinearMap.mem_range]
  simp only [DFunLike.ext'_iff, weightedE1MFₗ_apply, coe_weightedE1MF, ModularForm.coe_restrict,
    CharIndex.weightOneForm_def, normalizedCharE1MFRaise_eq_smul, FunLike.coe_smul,
    DirichletCharacter.coe_charE1MFRaise, ← weightedE1_smul]
  exact ⟨_, rfl⟩

end TauCeti.EisensteinSeries
