/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.Padics.SpecialLinearGroup.FirstCongruence
import TauCeti.NumberTheory.Padics.SpecialLinearGroup.SymmetricPower

/-!
# Regression examples: symmetric powers on the first congruence subgroups

These examples check from a downstream module that

* `G₁ ≤ SL₂(ℤ_p)` acts on `Symᵏ(ℚ_p²)` with image spanning `End(Symᵏ(ℚ_p²))`, for every prime,
  including `p = 2`, where `G₁` is not uniform;
* `G₁^m ≤ SL₂(ℤ_p)^m` acts on `⨂ᵢ Sym^{kᵢ}(ℚ_p²)` with image spanning its endomorphisms, and so
  every `ℚ_p`-algebra map `ℚ_p ⊗ ℤ_p[[G₁^m]] → End(⨂ᵢ Sym^{kᵢ}(ℚ_p²))` extending the action is
  surjective.
-/

open Matrix TauCeti
open scoped TensorProduct

variable (p : ℕ) [Fact p.Prime]

example (k : ℕ) :
    Submodule.span ℚ_[p] (Set.range fun h : firstCongruenceSubgroup (Fin 2) p ↦
      symPowerRep ℚ_[p] 2 k
        (SpecialLinearGroup.toGL (SpecialLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) h))) = ⊤ :=
  span_range_symPowerRep_specialLinearGroupMap_eq_top (isOpen_firstCongruenceSubgroup _ p) k

example (k : ℕ) :
    Submodule.span ℚ_[2] (Set.range fun h : firstCongruenceSubgroup (Fin 2) 2 ↦
      symPowerRep ℚ_[2] 2 k
        (SpecialLinearGroup.toGL (SpecialLinearGroup.map (algebraMap ℤ_[2] ℚ_[2]) h))) = ⊤ :=
  span_range_symPowerRep_specialLinearGroupMap_eq_top (isOpen_firstCongruenceSubgroup _ 2) k

example (m : ℕ) (k : Fin m → ℕ) :
    Submodule.span ℚ_[p] (Set.range fun h : firstCongruenceProduct (Fin 2) p (Fin m) ↦
      PiTensorProduct.map fun i ↦ symPowerRep ℚ_[p] 2 (k i)
        (SpecialLinearGroup.toGL (SpecialLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) (h.val i)))) =
      ⊤ :=
  span_range_piTensorProduct_map_symPowerRep_eq_top (isOpen_firstCongruenceProduct _ p _) k

example (m : ℕ) (k : Fin m → ℕ)
    (Φ : ℚ_[p] ⊗[ℤ_[p]] completedGroupAlgebra ℤ_[p] (firstCongruenceProduct (Fin 2) p (Fin m))
      →ₐ[ℚ_[p]] Module.End ℚ_[p] (⨂[ℚ_[p]] i, Sym[ℚ_[p]]^(k i)(Fin 2 → ℚ_[p])))
    (hΦ : ∀ h, Φ (1 ⊗ₜ completedGroupAlgebra.of ℤ_[p] _ h) =
      PiTensorProduct.map fun i ↦ symPowerRep ℚ_[p] 2 (k i)
        (SpecialLinearGroup.toGL (SpecialLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) (h.val i)))) :
    Function.Surjective Φ :=
  surjective_of_apply_one_tmul_of_eq_piTensorProduct_map (isOpen_firstCongruenceProduct _ p _) k Φ
    hΦ
