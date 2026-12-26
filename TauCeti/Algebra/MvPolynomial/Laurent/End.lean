/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import TauCeti.Algebra.MvPolynomial.Laurent.Basic
import TauCeti.Algebra.Algebra.Subalgebra.LmulCentralizer

/-!
# Endomorphisms commuting with multiplication by Laurent variables

An endomorphism of the Laurent ring that commutes with multiplication by each variable is
multiplication by its value at one. Only the variables themselves are needed: commuting with a
unit implies commuting with its inverse. This is the Laurent counterpart of the polynomial
statement `LinearMap.commute_mulLeft_X_iff`, and it needs no finiteness of the set of variables.
-/

public section

namespace TauCeti.LaurentRing

variable {R K : Type*} [CommSemiring R]

/-- A subalgebra of the Laurent ring containing the variables and their inverses is everything. -/
theorem eq_top_of_X_mem {S : Subalgebra R (LaurentRing R K)} (hX : ∀ i, X i ∈ S)
    (hX' : ∀ i : K, (↑(unitX (R := R) i)⁻¹ : LaurentRing R K) ∈ S) : S = ⊤ := by
  let u (i : K) : Sˣ :=
    ⟨⟨X i, hX i⟩, ⟨_, hX' i⟩, Subtype.ext (X_mul_inv_unitX i), Subtype.ext (inv_unitX_mul_X i)⟩
  have h : S.val.comp (aeval u) = AlgHom.id R _ := algHom_ext fun i ↦ by simp [u]
  refine eq_top_iff.mpr fun p _ ↦ ?_
  have hp : (aeval u p : LaurentRing R K) = p := by simpa using congr($h p)
  exact hp ▸ (aeval u p).property

/-- An endomorphism of the Laurent ring commutes with multiplication by every variable if and
only if it is multiplication by its value at one. -/
theorem commute_mulLeft_X_iff {f : Module.End R (LaurentRing R K)} :
    (∀ i, Commute f (LinearMap.mulLeft R (X i))) ↔ f = LinearMap.mulLeft R (f 1) := by
  refine ⟨fun h ↦ ?_, fun hf i ↦ ?_⟩
  · have hX (i : K) : X i ∈ Subalgebra.lmulCentralizer R {f} := by
      rw [Subalgebra.mem_lmulCentralizer_iff]
      rintro _ rfl p
      simpa using LinearMap.congr_fun (h i).eq p
    have htop := eq_top_of_X_mem hX fun i ↦
      Subalgebra.inv_mem_lmulCentralizer R (by simpa using hX i)
    refine LinearMap.ext fun p ↦ ?_
    rw [Subalgebra.apply_eq_mul_apply_one_of_mem_lmulCentralizer R
      (htop ▸ Algebra.mem_top : p ∈ Subalgebra.lmulCentralizer R {f}) rfl,
      LinearMap.mulLeft_apply, mul_comm]
  · rw [hf]
    exact LinearMap.ext fun p ↦ by simp [mul_left_comm]

end TauCeti.LaurentRing
