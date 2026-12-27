/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticStatistics.ArithmeticFamily.LocalInvariants
public import TauCeti.NumberTheory.BinaryQuartic.Family
public import TauCeti.NumberTheory.BinaryQuartic.OrbitWeight
import TauCeti.NumberTheory.BinaryQuartic.LocalTranslates

/-!
# Soluble quartics of an elliptic family

The integral forms counted for a family `F` lie above the invariant pairs of its minimal
short equations. The theorem `mem_locallySolubleForms_iff` characterizes them using
the real condition and the nonsingular p-adic closures of these pairs.

The functions `quarticWeight` and `padicQuarticWeight` assign the reciprocal orbit weight
on these sets and vanish elsewhere. At a finite place the weight is strictly positive
on the local set and is constant across all integral representatives of a field orbit.

## Reference

M. Bhargava and A. Shankar, *Binary quartic forms having bounded invariants, and the
boundedness of the average rank of elliptic curves*, Ann. of Math. 181 (2015),
§§3.2–3.3, the weights in Propositions 3.6 and 3.9.
-/

public section

open scoped MatrixGroups

namespace TauCeti.EllipticFamily

open BinaryQuartic

variable {F : Set Carrier} {p : ℕ} [Fact p.Prime]

/-- **Local tests for membership in S(F).** The finite tests use the actual closures
away from the singular locus, even if the defining constraints are larger. -/
theorem mem_locallySolubleForms_iff
    {U : Set (ℝ × ℝ)} {V : (p : ℕ) → [Fact p.Prime] → Set (ℤ_[p] × ℤ_[p])}
    (hF : ∀ E : Carrier, E ∈ F ↔ ((E.invI : ℝ), (E.invJ : ℝ)) ∈ U ∧
      ∀ (p : ℕ) [Fact p.Prime], ((E.invI : ℤ_[p]), (E.invJ : ℤ_[p])) ∈ V p)
    (hc : ∀ (p : ℕ) [Fact p.Prime], ∀ q ∈ closure (V p), 4 * q.1 ^ 3 - q.2 ^ 2 ≠ 0 → q ∈ V p)
    (hU : ∀ t : ℝ, 0 < t → ∀ q ∈ U, (t ^ 2 * q.1, t ^ 3 * q.2) ∈ U)
    {f : BinaryQuartic ℤ} :
    f ∈ locallySolubleForms (Carrier.invariants '' F) ↔
      Int.castRingHom ℝ ∘ f ∈ realSolubleForms U ∧
      ∀ (p : ℕ) [Fact p.Prime],
        Int.castRingHom ℤ_[p] ∘ f ∈ padicSolubleForms (invLocal F p) :=
  mem_locallySolubleForms_iff_local (mem_image_invariants_iff_local hF hc) hU

/-- The reciprocal rational orbit weight on the family's locally soluble forms.
As for `integralOrbitWeight`, an infinite coset set gives value zero. -/
noncomputable def quarticWeight (F : Set Carrier) : BinaryQuartic ℤ → ℝ :=
  (locallySolubleForms (Carrier.invariants '' F)).indicator fun f ↦
    (integralOrbitWeight (Int.castRingHom ℚ ∘ f) (Int.castRingHom ℚ) : ℝ)⁻¹

theorem quarticWeight_apply (F : Set Carrier) (f : BinaryQuartic ℤ) :
    quarticWeight F f = (locallySolubleForms (Carrier.invariants '' F)).indicator
      (fun a ↦ (integralOrbitWeight (Int.castRingHom ℚ ∘ a) (Int.castRingHom ℚ) : ℝ)⁻¹) f :=
  (rfl)

@[simp] theorem quarticWeight_smul (F : Set Carrier) (g : PGL(2, ℤ)) (f : BinaryQuartic ℤ) :
    quarticWeight F (g • f) = quarticWeight F f := by
  classical
  simp only [quarticWeight_apply, Set.indicator, smul_mem_locallySolubleForms_iff,
    ← projGenLinGroup_map_smul_comp, integralOrbitWeight_smul]

/-- The reciprocal local orbit weight on the family's soluble p-adic forms. -/
noncomputable def padicQuarticWeight (F : Set Carrier) (p : ℕ) [Fact p.Prime] :
    BinaryQuartic ℤ_[p] → ℝ :=
  (padicSolubleForms (invLocal F p)).indicator fun f ↦
    (integralOrbitWeight (algebraMap ℤ_[p] ℚ_[p] ∘ f) (algebraMap ℤ_[p] ℚ_[p]) : ℝ)⁻¹

theorem padicQuarticWeight_apply (F : Set Carrier) (p : ℕ) [Fact p.Prime]
    (f : BinaryQuartic ℤ_[p]) :
    padicQuarticWeight F p f = (padicSolubleForms (invLocal F p)).indicator
      (fun a ↦ (integralOrbitWeight (algebraMap ℤ_[p] ℚ_[p] ∘ a)
        (algebraMap ℤ_[p] ℚ_[p]) : ℝ)⁻¹) f :=
  (rfl)

/-- Every form satisfying the local invariant condition is nonsingular. -/
theorem disc_ne_zero_of_mem_padicSolubleForms {f : BinaryQuartic ℤ_[p]}
    (hf : f ∈ padicSolubleForms (invLocal F p)) : disc f ≠ 0 :=
  disc_ne_zero_of_mem_scaledInvariantPairs (fun _ _ h ↦ (mem_invLocal.mp h).2)
    (mem_padicSolubleForms.mp hf).2

/-- Finiteness of the local coset set ensures that taking the reciprocal preserves
the full support of the local condition. -/
@[simp] theorem padicQuarticWeight_pos_iff {f : BinaryQuartic ℤ_[p]} :
    0 < padicQuarticWeight F p f ↔ f ∈ padicSolubleForms (invLocal F p) := by
  rw [padicQuarticWeight_apply]
  by_cases h : f ∈ padicSolubleForms (invLocal F p)
  · rw [Set.indicator_of_mem h, inv_pos, Nat.cast_pos]
    exact iff_of_true (integralOrbitWeight_pos_of_disc_ne_zero PadicInt.irreducible_p f
      (disc_ne_zero_of_mem_padicSolubleForms h)) h
  · simp [h]

/-- Changing the integral representative within a p-adic orbit preserves the weight. -/
theorem padicQuarticWeight_eq_of_smul_eq {f f' : BinaryQuartic ℤ_[p]} {g : PGL(2, ℚ_[p])}
    (h : g • (algebraMap ℤ_[p] ℚ_[p] ∘ f) = algebraMap ℤ_[p] ℚ_[p] ∘ f') :
    padicQuarticWeight F p f = padicQuarticWeight F p f' := by
  classical
  simp only [padicQuarticWeight_apply, Set.indicator, mem_padicSolubleForms_iff_of_smul_eq h,
    ← h, integralOrbitWeight_smul]

@[simp] theorem padicQuarticWeight_smul (F : Set Carrier) (g : PGL(2, ℤ_[p]))
    (f : BinaryQuartic ℤ_[p]) :
    padicQuarticWeight F p (g • f) = padicQuarticWeight F p f :=
  (padicQuarticWeight_eq_of_smul_eq (projGenLinGroup_map_smul_comp f _ g)).symm

end TauCeti.EllipticFamily
