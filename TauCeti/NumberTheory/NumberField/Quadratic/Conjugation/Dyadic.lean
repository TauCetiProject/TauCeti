/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import TauCeti.RingTheory.DedekindDomain.HeightOneSpectrumAction
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Ramification
import TauCeti.NumberTheory.Multiquadratic.ResidueDegree
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.FinitePlace

/-!
# The decomposition of `2` in a quadratic field

Let `L = ℚ(√a)` for a squarefree integer `a`, and let `v` be a place of `L` above `2`. The prime `2`
splits in `L` if `a ≡ 1 mod 8`, is inert if `a ≡ 5 mod 8`, and ramifies if `a ≢ 1 mod 4`. This file
states this in terms of `v`: its ramification index, its residue degree, and whether it is stable
under the conjugation of `L`.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.ramificationIdx_eq_ite_emod_four_eq_one`: `e(v)` is `1` if
  `a ≡ 1 mod 4`, and `2` otherwise.
* `IsDedekindDomain.HeightOneSpectrum.inertiaDeg_eq_ite_emod_eight_eq_five`: `f(v)` is `2` if
  `a ≡ 5 mod 8`, and `1` otherwise.
* `IsDedekindDomain.HeightOneSpectrum.smul_eq_self_iff_emod_eight_ne_one`: the conjugation fixes `v`
  exactly when `a ≢ 1 mod 8`.
-/

public section

open IntermediateField NumberField TauCeti
open scoped Pointwise

namespace IsDedekindDomain.HeightOneSpectrum

variable {L : Type*} [Field L] [NumberField L] (v : HeightOneSpectrum (𝓞 L))
  [v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)})] {a : ℤ} {α : L}

/-- Let `L = ℚ(√a)` for a squarefree integer `a`. A place above `2` is unramified over `ℚ` if
`a ≡ 1 mod 4`, and has ramification index `2` otherwise. -/
theorem ramificationIdx_eq_ite_emod_four_eq_one (ha : Squarefree a) (hα : α ^ 2 = a)
    (htop : adjoin ℚ {α} = ⊤) : v.asIdeal.ramificationIdx ℤ = if a % 4 = 1 then 1 else 2 := by
  have h := Multiquadratic.ramificationIdx_eq_ite_dvd_fundamentalDiscriminant (𝔭 := v.asIdeal) ha
    (by simpa using hα)
    (Algebra.adjoin_eq_top_of_intermediateField (fun x _ ↦ Algebra.IsAlgebraic.isAlgebraic x) htop)
    Nat.prime_two
  rw [h, Nat.cast_ofNat, ← ite_not]
  simp only [Multiquadratic.two_not_dvd_fundamentalDiscriminant_iff_mod_four_eq_one]

/-- A quadratic field `ℚ(√a)`, for an integer `a` that is not a square, has degree two. -/
private theorem isQuadraticExtension_of_sq_eq (ha : ¬IsSquare (a : ℚ)) (hα : α ^ 2 = a)
    (htop : adjoin ℚ {α} = ⊤) : Algebra.IsQuadraticExtension ℚ L where
  finrank_eq_two' := by
    rw [← finrank_top', ← htop]
    exact TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare
      (by simpa using hα) ha

/-- Let `L = ℚ(√a)` for a squarefree integer `a`. A place above `2` has residue degree `2` over `ℚ`
if `a ≡ 5 mod 8`, and `1` otherwise. -/
theorem inertiaDeg_eq_ite_emod_eight_eq_five (ha : Squarefree a) (hα : α ^ 2 = a)
    (htop : adjoin ℚ {α} = ⊤) : v.asIdeal.inertiaDeg ℤ = if a % 8 = 5 then 2 else 1 := by
  classical
  by_cases ha4 : a % 4 = 1
  · have hr : ∀ _ : Unit, α ^ 2 = algebraMap ℤ L a := fun _ ↦ by simpa using hα
    have htop' : adjoin ℚ (Set.range fun _ : Unit ↦ α) = ⊤ := by simpa using htop
    split_ifs with ha8
    · exact (Multiquadratic.inertiaDeg_eq_two_iff_exists_mod_eight_eq_five hr htop' (fun _ ↦ ha4)
        v.asIdeal).mpr ⟨(), ha8⟩
    · exact (Multiquadratic.inertiaDeg_eq_one_iff_forall_mod_eight_eq_one hr htop' (fun _ ↦ ha4)
        v.asIdeal).mpr fun _ ↦ by omega
  · -- Here `e = 2`, and `e f` divides `2`.
    have := isQuadraticExtension_of_sq_eq
      (ha.isSquare_intCast_rat_iff_eq_one.not.mpr (by omega)) hα htop
    obtain ⟨σ, hσ⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_ne_one ℚ L
    have hef := v.ramificationIdx_mul_inertiaDeg_eq_ite ℤ hσ
    have hf := v.asIdeal.inertiaDeg_pos ℤ
    rw [v.ramificationIdx_eq_ite_emod_four_eq_one ha hα htop, ite_eq_right ha4] at hef
    rw [ite_eq_right (by omega)]
    split_ifs at hef <;> omega

/-- Let `L = ℚ(√a)` for a squarefree integer `a`, with conjugation `τ`. A place above `2` is stable
under `τ` exactly when `a ≢ 1 mod 8`, that is, when `2` does not split in `L`. -/
theorem smul_eq_self_iff_emod_eight_ne_one {τ : L ≃ₐ[ℚ] L} (hτ : τ ≠ 1) (ha : Squarefree a)
    (hα : α ^ 2 = a) (htop : adjoin ℚ {α} = ⊤) : τ • v = v ↔ a % 8 ≠ 1 := by
  classical
  have ha1 : a ≠ 1 := by
    rintro rfl
    refine hτ (TauCeti.IntermediateField.algEquiv_eq_one_of_adjoin_eq_top htop ?_)
    rintro _ rfl
    rcases sq_eq_one_iff.mp (hα.trans Int.cast_one) with rfl | rfl <;> simp
  have := isQuadraticExtension_of_sq_eq (ha.isSquare_intCast_rat_iff_eq_one.not.mpr ha1) hα htop
  have hef := v.ramificationIdx_mul_inertiaDeg_eq_ite ℤ hτ
  rw [v.ramificationIdx_eq_ite_emod_four_eq_one ha hα htop,
    v.inertiaDeg_eq_ite_emod_eight_eq_five ha hα htop] at hef
  by_cases hv : τ • v = v
  · simp only [hv, ite_true, true_iff] at hef ⊢
    split_ifs at hef <;> omega
  · simp only [hv, ite_false, false_iff] at hef ⊢
    split_ifs at hef <;> omega

end IsDedekindDomain.HeightOneSpectrum
