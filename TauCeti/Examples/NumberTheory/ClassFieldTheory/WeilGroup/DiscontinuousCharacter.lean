/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Normed.Field.ZPowers
import TauCeti.Examples.Topology.Algebra.Group.DiscontinuousAutReal

/-!
# A real Weil character with no continuous tempering twist

For split GL₁ the adjoint group is trivial. Without continuity, boundedness in the adjoint
group need not give a continuous twist with relatively compact image. Transport a discontinuous
additive automorphism of the reals through the logarithm and exponential, then pull the
resulting positive character back along the quotient map from the real Weil group.
-/

public section

namespace TauCeti.ClassFieldTheory.WeilGroupReal

open Multiplicative

/-- A positive character of the real units whose pullback has discontinuous modulus and
cannot be made tempered by any continuous complex character of the real Weil group. -/
theorem exists_positive_character_no_continuous_tempering_twist :
    ∃ χ : ℝˣ →* ℂˣ, (∀ t, ∃ r : ℝ, 0 < r ∧ (χ t : ℂ) = r) ∧
      ¬ Continuous (fun w ↦ ‖(χ (norm w) : ℂ)‖) ∧
      ∀ a : WeilGroupReal →ₜ* ℂˣ,
        ¬ IsCompact (closure (Set.range (a.toMonoidHom * χ.comp norm))) := by
  obtain ⟨φ, hφ⟩ := DiscontinuousAutReal.exists_mulAut_not_continuous
  let l : ℝˣ →* Multiplicative ℝ :=
    { toFun := fun t ↦ ofAdd (Real.log (t : ℝ))
      map_one' := by simp
      map_mul' := fun s t ↦ by rw [Units.val_mul, Real.log_mul s.ne_zero t.ne_zero, ofAdd_add] }
  let χ := (Complex.ofRealHom.toMonoidHom.comp
    (Real.expMonoidHom.comp (φ.toMonoidHom.comp l))).toHomUnits
  have hχ (t : ℝˣ) : (χ t : ℂ) = Real.exp (φ (ofAdd (Real.log (t : ℝ)))).toAdd := rfl
  have hd : ¬ Continuous (fun w ↦ ‖(χ (norm w) : ℂ)‖) := by
    intro h
    have hc : Continuous (fun t : ℝˣ ↦ ‖(χ t : ℂ)‖) := isQuotientMap_norm.continuous_iff.2 h
    let e (x : ℝ) := Units.mk0 (Real.exp x) (Real.exp_pos x).ne'
    have he : Continuous e := Units.isEmbedding_val₀.continuous_iff.2 Real.continuous_exp
    apply hφ
    change Continuous (fun x : ℝ ↦ (φ (ofAdd x)).toAdd)
    convert ((hc.comp he).log fun x ↦ (χ (e x)).norm_pos.ne') using 1
    ext x
    simp [e, hχ]
  refine ⟨χ, fun t ↦ ⟨_, Real.exp_pos _, hχ t⟩, hd, fun a ha ↦ hd ?_⟩
  have heq (w : WeilGroupReal) : ‖(χ (norm w) : ℂ)‖ = ‖(a w : ℂ)‖⁻¹ := by
    have hu := (isCompact_closure_range_iff_norm_eq_one _).mp ha w
    change ‖(a w : ℂ) * (χ (norm w) : ℂ)‖ = 1 at hu
    rw [norm_mul] at hu
    exact eq_inv_of_mul_eq_one_right hu
  simp_rw [heq]
  exact (Units.continuous_val.comp a.continuous).norm.inv₀ fun w ↦ (a w).norm_pos.ne'

end TauCeti.ClassFieldTheory.WeilGroupReal
