/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
public import TauCeti.FieldTheory.RatFunc.Specialization
import TauCeti.FieldTheory.RatFunc.LatticeApproximation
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

* `TauCeti.exists_eq_algebraMap_add_X_mul_of_mem_regularSubring_zero` and
  `TauCeti.exists_eq_algebraMap_add_X_inv_mul_of_mem_integers_infty`: the decompositions
  `A₀ = K + T A₀` and `A_∞ = K + T⁻¹ A_∞`. The versions inside the rings are
  `TauCeti.exists_eq_algebraMap_add_zeroUniformizer_mul` and
  `TauCeti.exists_eq_algebraMap_add_inftyUniformizer_mul`.
* `TauCeti.not_isUnit_zeroUniformizer` and `TauCeti.not_isUnit_inftyUniformizer`: the uniformizers
  are not units.
* `TauCeti.exists_zeroUniformizer_pow_mul_eq_algebraMap` and
  `TauCeti.exists_inftyUniformizer_pow_mul_eq_algebraMap`: a power of the uniformizer moves a given
  rational function into the ring.
* `Submodule.ratFunc_X_smul_mem_of_regularSubring_zero` and
  `Submodule.ratFunc_X_inv_smul_mem_of_integers_infty`: modules over `A₀` are stable under `T`, and
  modules over `A_∞` under `T⁻¹`.
-/

public section

open Equiv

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

/-- The image of the uniformizer at zero in `K(T)` is `T`. -/
theorem algebraMap_zeroUniformizer :
    algebraMap (regularSubring (0 : K)) (RatFunc K) (zeroUniformizer K) = RatFunc.X := by
  rw [Algebra.algebraMap_ofSubring, Subring.subtype_apply, coe_zeroUniformizer]

/-- The image of the uniformizer at infinity in `K(T)` is `T⁻¹`. -/
theorem algebraMap_inftyUniformizer :
    algebraMap (Place.infty K).integers (RatFunc K) (inftyUniformizer K) = RatFunc.X⁻¹ := by
  rw [ValuationSubring.algebraMap_apply, coe_inftyUniformizer]

variable (K) in
/-- `T` is not a unit of the ring of functions regular at `T = 0`. -/
theorem not_isUnit_zeroUniformizer : ¬ IsUnit (zeroUniformizer K) := by
  intro h
  obtain ⟨r, hr⟩ := h.exists_right_inv
  refine inv_X_notMem_regularSubring_zero K ?_
  rw [inv_eq_of_mul_eq_one_right (b := (r : RatFunc K)) (by simpa using congrArg Subtype.val hr)]
  exact r.property

variable (K) in
/-- `T⁻¹` is not a unit of the ring of functions regular at `T = ∞`. -/
theorem not_isUnit_inftyUniformizer : ¬ IsUnit (inftyUniformizer K) := by
  intro h
  obtain ⟨r, hr⟩ := h.exists_right_inv
  refine Place.X_notMem_integers_iff_eq_infty.mpr (rfl : Place.infty K = _) ?_
  rw [← inv_inv (RatFunc.X : RatFunc K),
    inv_eq_of_mul_eq_one_right (b := (r : RatFunc K)) (by simpa using congrArg Subtype.val hr)]
  exact r.property

/-- Every rational function is moved into the ring of functions regular at `T = 0` by a power of
the uniformizer. -/
theorem exists_zeroUniformizer_pow_mul_eq_algebraMap (f : RatFunc K) :
    ∃ (n : ℕ) (r : regularSubring (0 : K)),
      algebraMap (regularSubring (0 : K)) (RatFunc K) (zeroUniformizer K) ^ n * f =
        algebraMap (regularSubring (0 : K)) (RatFunc K) r := by
  obtain ⟨n, hn⟩ := f.exists_X_pow_mul_mem_regularSubring
  exact ⟨n, ⟨_, hn⟩, by
    rw [algebraMap_zeroUniformizer, Algebra.algebraMap_ofSubring, Subring.subtype_apply]⟩

/-- Every rational function is moved into the ring of functions regular at `T = ∞` by a power of
the uniformizer. -/
theorem exists_inftyUniformizer_pow_mul_eq_algebraMap (f : RatFunc K) :
    ∃ (n : ℕ) (r : (Place.infty K).integers),
      algebraMap (Place.infty K).integers (RatFunc K) (inftyUniformizer K) ^ n * f =
        algebraMap (Place.infty K).integers (RatFunc K) r := by
  obtain ⟨n, hn⟩ := f.exists_X_inv_pow_mul_mem_integers_infty
  exact ⟨n, ⟨_, hn⟩, by rw [algebraMap_inftyUniformizer, ValuationSubring.algebraMap_apply]⟩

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

/-- A module over the functions regular at `T = 0` is stable under `T`. -/
theorem _root_.Submodule.ratFunc_X_smul_mem_of_regularSubring_zero
    (L : Submodule (regularSubring (0 : K)) V) {x : V} (hx : x ∈ L) :
    (RatFunc.X : RatFunc K) • x ∈ L := by
  simpa only [zeroUniformizer_smul] using L.smul_mem (zeroUniformizer K) hx

/-- A module over the functions regular at `T = ∞` is stable under `T⁻¹`. -/
theorem _root_.Submodule.ratFunc_X_inv_smul_mem_of_integers_infty
    (L : Submodule (Place.infty K).integers V) {x : V} (hx : x ∈ L) :
    (RatFunc.X : RatFunc K)⁻¹ • x ∈ L := by
  simpa only [inftyUniformizer_smul] using L.smul_mem (inftyUniformizer K) hx

end SMul

/-- **The residue field at zero is `K`.** Every function regular at `T = 0` is a constant plus `T`
times a function regular at `T = 0`. -/
theorem exists_eq_algebraMap_add_X_mul_of_mem_regularSubring_zero {f : RatFunc K}
    (hf : f ∈ regularSubring 0) :
    ∃ c : K, ∃ g ∈ regularSubring (0 : K), f = algebraMap K (RatFunc K) c + RatFunc.X * g := by
  simpa only [map_zero, sub_zero, RatFunc.algebraMap_X] using
    exists_eq_algebraMap_add_X_sub_C_mul hf

/-- **The residue field at infinity is `K`.** Every function regular at `T = ∞` is a constant plus
`T⁻¹` times a function regular at `T = ∞`. -/
theorem exists_eq_algebraMap_add_X_inv_mul_of_mem_integers_infty {f : RatFunc K}
    (hf : f ∈ (Place.infty K).integers) :
    ∃ c : K, ∃ g ∈ (Place.infty K).integers,
      f = algebraMap K (RatFunc K) c + RatFunc.X⁻¹ * g := by
  obtain ⟨c, g, hg, h⟩ := exists_eq_algebraMap_add_X_mul_of_mem_regularSubring_zero
    (RatFunc.branchPointAut_swap_zero_two_mem_regularSubring_zero_iff.2 hf)
  refine ⟨c, _, RatFunc.branchPointAut_swap_zero_two_mem_integers_infty_iff.2 hg, ?_⟩
  have h' := congrArg (RatFunc.branchPointAut K (swap 0 2)) h
  rwa [RatFunc.branchPointAut_swap_zero_two_apply_apply, map_add, map_mul, AlgEquiv.commutes,
    RatFunc.branchPointAut_swap_zero_two_X] at h'

/-- `A₀ = K + T A₀`, as a statement inside the ring `A₀` of functions regular at `T = 0`. -/
theorem exists_eq_algebraMap_add_zeroUniformizer_mul (r : regularSubring (0 : K)) :
    ∃ (c : K) (g : regularSubring (0 : K)),
      r = algebraMap K (regularSubring (0 : K)) c + zeroUniformizer K * g := by
  obtain ⟨c, g, hg, h⟩ := exists_eq_algebraMap_add_X_mul_of_mem_regularSubring_zero r.property
  exact ⟨c, ⟨g, hg⟩, Subtype.ext (by simpa using h)⟩

/-- `A_∞ = K + T⁻¹ A_∞`, as a statement inside the ring `A_∞` of functions regular at `T = ∞`. -/
theorem exists_eq_algebraMap_add_inftyUniformizer_mul (r : (Place.infty K).integers) :
    ∃ (c : K) (g : (Place.infty K).integers),
      r = algebraMap K (Place.infty K).integers c + inftyUniformizer K * g := by
  obtain ⟨c, g, hg, h⟩ := exists_eq_algebraMap_add_X_inv_mul_of_mem_integers_infty r.property
  exact ⟨c, ⟨g, hg⟩, Subtype.ext (by simpa using h)⟩

end TauCeti
