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
short equations. Suppose a real condition stable under positive weighted scaling
`(I, J) ↦ (t² I, t³ J)` and p-adic conditions closed in the nonsingular locus define `F`.
Then `mem_locallySolubleForms_iff` characterizes these forms using the real condition
and the nonsingular parts of the p-adic closures of the family's invariant pairs.

The functions `quarticWeight` and `padicQuarticWeight` assign the reciprocal orbit weight
on these sets and vanish elsewhere. Each weight is constant on integral
representatives of a rational or p-adic orbit, respectively. The p-adic weight is
strictly positive on the local set.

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

/-- Suppose the real condition `U` and p-adic conditions `V p` define `F`, each `V p` is
closed in the nonsingular locus, and `U` is stable under `(I, J) ↦ (t² I, t³ J)` for `t > 0`.
An integral form belongs to `locallySolubleForms (Carrier.invariants '' F)` exactly when
its real image lies in `realSolubleForms U` and its p-adic image lies in
`padicSolubleForms (invLocal F p)` for every prime `p`. -/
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

/-- Changing the integral representative within a rational orbit preserves the weight. -/
theorem quarticWeight_eq_of_smul_eq {f f' : BinaryQuartic ℤ} {g : PGL(2, ℚ)}
    (h : g • (Int.castRingHom ℚ ∘ f) = Int.castRingHom ℚ ∘ f') :
    quarticWeight F f = quarticWeight F f' := by
  classical
  simp only [quarticWeight_apply, Set.indicator, mem_locallySolubleForms_iff_of_smul_eq h,
    ← h, integralOrbitWeight_smul]

@[simp] theorem quarticWeight_smul (F : Set Carrier) (g : PGL(2, ℤ)) (f : BinaryQuartic ℤ) :
    quarticWeight F (g • f) = quarticWeight F f :=
  (quarticWeight_eq_of_smul_eq (projGenLinGroup_map_smul_comp f _ g)).symm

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

/-- The local weight is positive exactly on `padicSolubleForms (invLocal F p)`. -/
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
