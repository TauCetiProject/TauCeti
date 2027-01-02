/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.ZpExtension.LayerGenerator
public import TauCeti.NumberTheory.ClassGroup.ZpExtension.Limit
public import TauCeti.RingTheory.Iwasawa.LayerOperators

/-!
# Layer operators on p-adic class groups

The endomorphism `γ - 1` is the finite-layer value of the power-series variable.
The layer relation vanishes at this endomorphism. The transition polynomial gives
extension after norm upstairs and norm after extension downstairs.

See R. Sharifi, *Iwasawa Theory*, Definition 3.2.3 and Remark 2.4.3.
-/

public section

open Polynomial TauCeti.Iwasawa

namespace TauCeti.ZpExtension

variable {p : ℕ} [Fact p.Prime] {K L : Type*} [Field K] [Field L] [Algebra K L]
  (E : ZpExtension p K L) (γ : Gal(L/K))

/-- The action on the p-adic class group factors through the cyclic group of order `p^n`. -/
theorem padicClassGroupRep_pow_eq_one (n : ℕ) :
    E.padicClassGroupRep n γ ^ p ^ n = 1 := by
  have h : γ ^ p ^ n ∈
      (AlgEquiv.restrictNormalHom (E.layer n) : Gal(L/K) →* Gal(E.layer n/K)).ker := by
    rw [IntermediateField.restrictNormalHom_ker, E.fixingSubgroup_layer]
    exact E.mem_layerSubgroup_iff_exists_pow_eq.mpr ⟨γ, rfl⟩
  rw [← map_pow, E.padicClassGroupRep_def, ← MonoidHom.mem_ker]
  apply Representation.ker_le_ker_baseChange
  simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp h, map_one]

/-- The layer relation annihilates the corresponding p-adic class group. -/
theorem aeval_growthTransition_zero_left_padicClassGroupRep (n : ℕ) :
    aeval (E.padicClassGroupRep n γ - 1) (growthTransition p ℤ_[p] 0 n) = 0 := by
  simp [E.padicClassGroupRep_pow_eq_one]

variable [NumberField K] {m n : ℕ}

/-- On the lower class group the norm operator acts by its augmentation. -/
theorem aeval_growthTransition_padicClassGroupRep_lower (h : m ≤ n) (x : E.padicClassGroup m) :
    aeval (E.padicClassGroupRep m γ - 1) (growthTransition p ℤ_[p] (m + 1) n) x =
      E.padicLayerNorm h (E.padicLayerExtend h x) := by
  rw [aeval_growthTransition_sub_one_of_pow_eq_one n (E.padicClassGroupRep_pow_eq_one γ m),
    E.padicLayerNorm_padicLayerExtend, ← Nat.cast_pow, natCast_apply_eq_smul]

/-- On the upper class group the norm operator sums the relative Galois action.
In particular, the formula also covers equal layers. -/
theorem aeval_growthTransition_padicClassGroupRep_upper (h : m ≤ n)
    (hγ : (Subgroup.closure ({γ} : Set Gal(L/K))).topologicalClosure = ⊤)
    (x : E.padicClassGroup n) :
    aeval (E.padicClassGroupRep n γ - 1) (growthTransition p ℤ_[p] (m + 1) n) x =
      E.padicLayerExtend h (E.padicLayerNorm h x) := by
  rw [aeval_growthTransition_sub_one m n, LinearMap.sum_apply,
    E.padicLayerExtend_padicLayerNorm h
      (E.isUnit_galEquiv_of_topologicalClosure_closure_eq_top hγ)]
  simp only [map_pow]

end TauCeti.ZpExtension
