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
  refine le_antisymm ?_ (Subalgebra.map_lmulCentralizer_le_centralizer_union ?_)
  · rw [Subalgebra.lmulCentralizer_def, Subalgebra.map_comap_eq]
    refine le_inf (Subalgebra.centralizer_le R _ _ Set.subset_union_right) ?_
    intro f hf
    refine ⟨f 1, ?_⟩
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.lmul_eq_mulLeft]
    exact (commute_mulLeft_X_iff.mp fun i ↦
      ((Subalgebra.mem_centralizer_iff R).mp hf _ (Or.inl ⟨i, rfl⟩)).symm).symm
  · rintro _ ⟨i, rfl⟩
    exact ⟨X i, Algebra.lmul_eq_mulLeft _ _ _⟩

end TauCeti.LaurentRing
