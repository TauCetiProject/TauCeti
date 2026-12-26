/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import TauCeti.Algebra.Algebra.Subalgebra.LmulCentralizer
public import TauCeti.Algebra.MvPolynomial.Laurent.Basic
import TauCeti.Algebra.Algebra.Bilinear
import TauCeti.Algebra.Algebra.Subalgebra.Centralizer
import TauCeti.Algebra.MvPolynomial.Laurent.Partial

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

/-- An endomorphism of the Laurent ring commutes with multiplication by every variable if and
only if it is multiplication by its value at one. -/
theorem commute_mulLeft_X_iff {f : Module.End R (LaurentRing R K)} :
    (∀ i, Commute f (LinearMap.mulLeft R (X i))) ↔ f = LinearMap.mulLeft R (f 1) := by
  refine ⟨fun h ↦ ?_, fun hf i ↦ ?_⟩
  · have hX (i : K) : X i ∈ Subalgebra.lmulCentralizer R {f} := by
      rw [Subalgebra.mem_lmulCentralizer_iff]
      rintro _ rfl p
      simpa using LinearMap.congr_fun (h i).eq p
    have htop : Subalgebra.lmulCentralizer R {f} = ⊤ := by
      apply eq_top_iff.mpr
      rw [← partiallyLaurent_univ]
      exact (partiallyLaurent_le_iff _).2 ⟨hX, fun i _ ↦
        Subalgebra.inv_mem_lmulCentralizer R (by simpa using hX i)⟩
    refine LinearMap.ext fun p ↦ ?_
    rw [Subalgebra.apply_eq_mul_apply_one_of_mem_lmulCentralizer R
      (htop ▸ Algebra.mem_top : p ∈ Subalgebra.lmulCentralizer R {f}) rfl,
      LinearMap.mulLeft_apply, mul_comm]
  · rw [hf]
    exact LinearMap.ext fun p ↦ by simp [mul_left_comm]

/-- The endomorphisms commuting with the Laurent variables and a family of operators are the
multiplications by Laurent polynomials whose left multiplication centralizes that family. -/
theorem centralizer_range_mulLeft_X_union (ℱ : Set (Module.End R (LaurentRing R K))) :
    Subalgebra.centralizer R
      (Set.range (fun i : K ↦ LinearMap.mulLeft R (X i : LaurentRing R K)) ∪ ℱ) =
      (Subalgebra.lmulCentralizer R ℱ).map (Algebra.lmul R _) := by
  ext f
  simp only [Subalgebra.mem_centralizer_iff, Set.mem_union, or_imp, forall_and,
    Set.forall_mem_range, Subalgebra.mem_map]
  constructor
  · rintro ⟨hX, hℱ⟩
    have hf : Algebra.lmul R (LaurentRing R K) (f 1) = f := by
      rw [Algebra.lmul_eq_lsmul, Algebra.lsmul_eq_mulLeft]
      exact (commute_mulLeft_X_iff.mp fun i ↦ (hX i).symm).symm
    refine ⟨f 1, ?_, hf⟩
    rwa [Subalgebra.lmulCentralizer_def, Subalgebra.mem_comap, hf, Subalgebra.mem_centralizer_iff]
  · rintro ⟨p, hp, rfl⟩
    rw [Subalgebra.lmulCentralizer_def, Subalgebra.mem_comap, Subalgebra.mem_centralizer_iff] at hp
    refine ⟨fun i ↦ ?_, hp⟩
    rw [← Algebra.lsmul_eq_mulLeft, ← Algebra.lmul_eq_lsmul]
    have h := Subalgebra.apply_mem_centralizer_range R (Algebra.lmul R (LaurentRing R K)) p
    rw [Subalgebra.mem_centralizer_iff] at h
    exact h _ ⟨X i, rfl⟩

end TauCeti.LaurentRing
