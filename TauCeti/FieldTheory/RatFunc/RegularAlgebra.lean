/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
public import TauCeti.FieldTheory.RatFunc.Specialization
import TauCeti.FieldTheory.RatFunc.Laurent.Regular

/-!
# Uniformizers of the rings of rational functions regular at zero and at infinity

Let `A₀ ⊆ K(T)` be the ring of functions regular at `T = 0` and `A_∞` the ring of functions regular
at `T = ∞`. Both are `K`-algebras, `T` is a uniformizer of `A₀` and `T⁻¹` is a uniformizer of
`A_∞`, and both have residue field `K`: `A₀ = K + T A₀` and `A_∞ = K + T⁻¹ A_∞`.

## Main definitions

* `TauCeti.zeroUniformizer`: `T` as an element of `A₀`.
* `TauCeti.inftyUniformizer`: `T⁻¹` as an element of `A_∞`.

## Main results

* `TauCeti.exists_eq_algebraMap_add_X_sub_C_mul`: a function regular at `T = t` is a constant plus
  `T - t` times a function regular at `T = t`.
* `TauCeti.exists_eq_algebraMap_add_X_mul` and `TauCeti.exists_eq_algebraMap_add_X_inv_mul`: the
  decompositions `A₀ = K + T A₀` and `A_∞ = K + T⁻¹ A_∞`.
-/

public section

open Equiv Polynomial

namespace TauCeti

open RationalSpecialization

variable {K : Type*} [Field K]

theorem X_mem_regularSubring_zero : (RatFunc.X : RatFunc K) ∈ regularSubring 0 := by
  simp

variable (K) in
/-- `T` as a uniformizer of the ring of functions regular at `T = 0`. -/
noncomputable def zeroUniformizer : regularSubring (0 : K) :=
  ⟨RatFunc.X, X_mem_regularSubring_zero⟩

variable (K) in
/-- `T⁻¹` as a uniformizer of the ring of functions regular at `T = ∞`. -/
noncomputable def inftyUniformizer : (Place.infty K).integers :=
  ⟨RatFunc.X⁻¹, Place.inv_X_mem_integers_infty⟩

@[simp]
theorem coe_zeroUniformizer : (zeroUniformizer K : RatFunc K) = RatFunc.X := by
  rw [zeroUniformizer]

@[simp]
theorem coe_inftyUniformizer : (inftyUniformizer K : RatFunc K) = RatFunc.X⁻¹ := by
  rw [inftyUniformizer]

section SMul

variable {V : Type*} [AddCommGroup V] [Module (RatFunc K) V]

/-- The uniformizer at zero acts as `T`. -/
@[simp]
theorem zeroUniformizer_smul (x : V) : zeroUniformizer K • x = (RatFunc.X : RatFunc K) • x := by
  rw [Subring.smul_def, coe_zeroUniformizer]

/-- The uniformizer at infinity acts as `T⁻¹`. -/
@[simp]
theorem inftyUniformizer_smul (x : V) :
    inftyUniformizer K • x = (RatFunc.X : RatFunc K)⁻¹ • x := by
  rw [← algebraMap_smul (RatFunc K), ValuationSubring.algebraMap_apply, coe_inftyUniformizer]

end SMul

/-- **The residue field at `t` is `K`.** Every function regular at `T = t` is a constant plus
`T - t` times a function regular at `T = t`. -/
theorem exists_eq_algebraMap_add_X_sub_C_mul {t : K} {f : RatFunc K} (hf : f ∈ regularSubring t) :
    ∃ c : K, ∃ g ∈ regularSubring t,
      f = algebraMap K (RatFunc K) c + algebraMap K[X] (RatFunc K) (X - C t) * g := by
  let r : regularSubring t := ⟨f, hf⟩
  let c := regularEval t r
  have h : r - ⟨_, algebraMap_mem_regularSubring t (C c)⟩ ∈ RingHom.ker (regularEval t) := by
    rw [RingHom.mem_ker, map_sub, regularEval_algebraMap, eval_C, sub_self]
  rw [ker_regularEval, Ideal.mem_span_singleton'] at h
  obtain ⟨g, hg⟩ := h
  have hg' := congrArg Subtype.val hg
  refine ⟨c, g, g.property, ?_⟩
  simp only [Subring.coe_mul, AddSubgroupClass.coe_sub, r] at hg'
  rw [mul_comm, hg']
  simp

/-- **The residue field at zero is `K`.** Every function regular at `T = 0` is a constant plus `T`
times a function regular at `T = 0`. -/
theorem exists_eq_algebraMap_add_X_mul {f : RatFunc K} (hf : f ∈ regularSubring 0) :
    ∃ c : K, ∃ g ∈ regularSubring (0 : K), f = algebraMap K (RatFunc K) c + RatFunc.X * g := by
  simpa only [map_zero, sub_zero, RatFunc.algebraMap_X] using
    exists_eq_algebraMap_add_X_sub_C_mul hf

/-- **The residue field at infinity is `K`.** Every function regular at `T = ∞` is a constant plus
`T⁻¹` times a function regular at `T = ∞`. -/
theorem exists_eq_algebraMap_add_X_inv_mul {f : RatFunc K} (hf : f ∈ (Place.infty K).integers) :
    ∃ c : K, ∃ g ∈ (Place.infty K).integers,
      f = algebraMap K (RatFunc K) c + RatFunc.X⁻¹ * g := by
  obtain ⟨c, g, hg, h⟩ := exists_eq_algebraMap_add_X_mul
    (RatFunc.branchPointAut_swap_zero_two_mem_regularSubring_zero_iff.2 hf)
  refine ⟨c, _, RatFunc.branchPointAut_swap_zero_two_mem_integers_infty_iff.2 hg, ?_⟩
  have h' := congrArg (RatFunc.branchPointAut K (swap 0 2)) h
  rwa [RatFunc.branchPointAut_swap_zero_two_apply_apply, map_add, map_mul, AlgEquiv.commutes,
    RatFunc.branchPointAut_swap_zero_two_X] at h'

end TauCeti
