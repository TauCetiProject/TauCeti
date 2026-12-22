/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Derivative.Serre.Iterate
public import TauCeti.RingTheory.PowerSeries.Borel

/-!
# Changing-weight Serre product jets

Given two Serre jet sequences with holomorphic zeroth jets, their binomial convolution is the
Serre jet sequence of their pointwise product. Holomorphy of every supplied jet follows from
holomorphy at order zero.
-/

public section
noncomputable section

open UpperHalfPlane Derivative
open scoped BigOperators Manifold

namespace TauCeti.ModularCovariantDifferentialEquations

/-- A finite supplied Serre jet sequence with arbitrary weights is holomorphic at its last
order when its zeroth jet is holomorphic. Only earlier recurrence identities are needed. -/
theorem mdifferentiable_of_eq_serreDerivative (w : ℕ → ℂ) (F : ℕ → ℍ → ℂ)
    (hF0 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F 0)) (n : ℕ)
    (hF : ∀ j < n, F (j + 1) = serreDerivative (w j) (F j)) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F n) := by
  induction n with
  | zero => exact hF0
  | succ n ih =>
      rw [hF n (Nat.lt_succ_self n)]
      exact serreDerivative_mdifferentiable _ (ih fun j hj => hF j (by omega))

/-- If `F` and `G` are Serre jet sequences of respective weights `a` and `b`, and their zeroth
jets are holomorphic, then the Serre derivative of weight `a + b + 2 * (n : ℂ)` sends their
order-`n` binomial product to the order-`n + 1` binomial product. -/
theorem serreDerivative_hurwitzMul (a b : ℂ) (F G : ℕ → ℍ → ℂ)
    (hF0 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F 0))
    (hG0 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (G 0)) (n : ℕ)
    (hF : ∀ j ≤ n, F (j + 1) = serreDerivative (a + 2 * (j : ℂ)) (F j))
    (hG : ∀ j ≤ n, G (j + 1) = serreDerivative (b + 2 * (j : ℂ)) (G j)) :
    serreDerivative (a + b + 2 * (n : ℂ)) (hurwitzMul F G n) =
      hurwitzMul F G (n + 1) := by
  classical
  have hF' (i : ℕ) (hi : i ≤ n) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i) :=
    mdifferentiable_of_eq_serreDerivative (fun j => a + 2 * (j : ℂ)) F hF0 i
      (fun j hj => hF j (by omega))
  have hG' (i : ℕ) (hi : i ≤ n) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (G i) :=
    mdifferentiable_of_eq_serreDerivative (fun j => b + 2 * (j : ℂ)) G hG0 i
      (fun j hj => hG j (by omega))
  rw [hurwitzMul_def]
  have hT (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (n.choose i • (F i * G (n - i))) :=
    by
      simpa only [Nat.cast_smul_eq_nsmul] using
        ((hF' i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).mul
          (hG' (n - i) (Nat.sub_le _ _))).const_smul (n.choose i : ℂ)
  rw [TauCeti.serreDerivative_sum hT]
  have hterm (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      serreDerivative (a + b + 2 * (n : ℂ)) (n.choose i • (F i * G (n - i))) =
        n.choose i • (F (i + 1) * G (n - i) + F i * G (n - i + 1)) := by
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hw : a + b + 2 * (n : ℂ) =
        (a + 2 * (i : ℂ)) + (b + 2 * ((n - i : ℕ) : ℂ)) := by
      rw [Nat.cast_sub hin]
      ring
    -- Mathlib supplies the first-order Serre product rule; Hurwitz multiplication supplies Pascal.
    have hs := TauCeti.serreDerivative_smul' (a + b + 2 * (n : ℂ))
      (n.choose i : ℂ) (F i * G (n - i))
    simp only [Nat.cast_smul_eq_nsmul] at hs
    rw [hs, hw, serreDerivative_mul _ _ (hF' i hin) (hG' (n - i) (Nat.sub_le _ _)),
      ← hF i hin, ← hG (n - i) (Nat.sub_le _ _)]
  rw [Finset.sum_congr rfl hterm]
  simpa only [smul_add, Finset.sum_add_distrib, hurwitzMul_def] using
    (hurwitzMul_succ F G n).symm

/-- The order-`n` Hurwitz product of holomorphic Serre jets is holomorphic; recurrence
identities only below order `n` are required. -/
theorem mdifferentiable_hurwitzMul (a b : ℂ) (F G : ℕ → ℍ → ℂ)
    (hF0 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F 0))
    (hG0 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (G 0)) (n : ℕ)
    (hF : ∀ j < n, F (j + 1) = serreDerivative (a + 2 * (j : ℂ)) (F j))
    (hG : ∀ j < n, G (j + 1) = serreDerivative (b + 2 * (j : ℂ)) (G j)) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (hurwitzMul F G n) := by
  classical
  rw [hurwitzMul_def]
  refine MDifferentiable.sum fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simpa only [Nat.cast_smul_eq_nsmul] using
    ((mdifferentiable_of_eq_serreDerivative (fun j => a + 2 * (j : ℂ)) F hF0 i
    (fun j hj => hF j (by omega))).mul
    (mdifferentiable_of_eq_serreDerivative (fun j => b + 2 * (j : ℂ)) G hG0 (n - i)
      (fun j hj => hG j (by omega)))).const_smul (n.choose i : ℂ)

/-- The binomial product is the unique sequence with the product initial value and this
recurrence. -/
theorem hurwitzMul_unique (a b : ℂ) (F G H : ℕ → ℍ → ℂ)
    (hF0 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F 0))
    (hG0 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (G 0))
    (hF : ∀ n, F (n + 1) = serreDerivative (a + 2 * (n : ℂ)) (F n))
    (hG : ∀ n, G (n + 1) = serreDerivative (b + 2 * (n : ℂ)) (G n))
    (hH0 : H 0 = F 0 * G 0)
    (hH : ∀ n, H (n + 1) = serreDerivative (a + b + 2 * (n : ℂ)) (H n)) :
    H = hurwitzMul F G := by
  funext n
  induction n with
  | zero => simpa using hH0
  | succ n ih =>
      rw [hH, ih, serreDerivative_hurwitzMul a b F G hF0 hG0 n (fun j _ => hF j)
        (fun j _ => hG j)]

/-- Arbitrary finite coordinate combinations commute with scalar Hurwitz product jets. -/
theorem hurwitzMul_sum_right {ι : Type*} (t : Finset ι) (c : ι → ℂ)
    (F : ℕ → ℍ → ℂ) (G : ι → ℕ → ℍ → ℂ) (n : ℕ) :
    hurwitzMul F (∑ r ∈ t, c r • G r) n =
      ∑ r ∈ t, c r • hurwitzMul F (G r) n := by
  classical
  let L : (ℕ → ℍ → ℂ) →ₗ[ℂ] (ℕ → ℍ → ℂ) :=
    { toFun := hurwitzMul F
      map_add' := hurwitzMul_add_right F
      map_smul' := fun c G => hurwitzMul_smul_right c F G }
  simpa only [L, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply] using
    congrFun (map_sum L (fun r => c r • G r) t |>.trans
    (Finset.sum_congr rfl fun r _ => L.map_smul (c r) (G r))) n

end TauCeti.ModularCovariantDifferentialEquations
