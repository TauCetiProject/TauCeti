/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import TauCeti.RingTheory.Invariant.Basic
import TauCeti.Algebra.Polynomial.BigOperators
import TauCeti.FieldTheory.Galois.IsGaloisGroup
import Mathlib.Algebra.Pointwise.Stabilizer
import TauCeti.FieldTheory.KrullTopology
import TauCeti.FieldTheory.Galois.OpenSubgroup

/-!
# Products of linear factors over Galois-stable finite sets

Suppose the fixed field of all automorphisms of `L / K` is `K`. For two finite sets that
each automorphism preserves or exchanges, `Finset.prod_X_sub_C_mem_lifts_or_exists_finrank_eq_two`
gives two possibilities. Both products of linear factors descend to `K`, or they are conjugate
over a quadratic subextension. This is the descent step for an odd factorization when the sets
partition the roots of a separable polynomial into two parts of odd cardinality.

## References

* M. Bhargava, B. H. Gross, X. Wang, *A positive proportion of locally soluble hyperelliptic
  curves over ℚ have no point over any odd degree extension*, J. Amer. Math. Soc.,
  arXiv:1310.7692.
-/

public section

open Polynomial IntermediateField Module
open scoped Pointwise

namespace Finset

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [DecidableEq L]

/-- **A Galois-stable pair of finite sets.** Let `K` be the fixed field of `Gal(L/K)`,
and let `s` and `t` be finite subsets of `L` such that each automorphism either maps `s` to `s`
and `t` to `t`, or exchanges `s` and `t`. Then either the products of `X - y` over `s` and over
`t` both have their coefficients in `K`, or there is an intermediate field `E` of degree two over
`K` such that the product over `s` has its coefficients in `E` and each automorphism that does
not fix `E` pointwise sends it to the product over `t`. -/
theorem prod_X_sub_C_mem_lifts_or_exists_finrank_eq_two [IsGaloisGroup (L ≃ₐ[K] L) K L]
    (s t : Finset L) (hst : ∀ σ : L ≃ₐ[K] L, σ • s = s ∧ σ • t = t ∨ σ • s = t ∧ σ • t = s) :
    (∏ y ∈ s, (X - C y) ∈ lifts (algebraMap K L) ∧
      ∏ y ∈ t, (X - C y) ∈ lifts (algebraMap K L)) ∨
    ∃ E : IntermediateField K L, finrank K E = 2 ∧ ∏ y ∈ s, (X - C y) ∈ lifts (algebraMap E L) ∧
      ∀ σ : L ≃ₐ[K] L, σ ∉ E.fixingSubgroup →
        (∏ y ∈ s, (X - C y)).map (σ : L →+* L) = ∏ y ∈ t, (X - C y) := by
  -- The orbit and openness calculations refer to the same point stabilizer.
  by_cases h : ∀ σ : L ≃ₐ[K] L, σ • s = s
  · have ht (σ : L ≃ₐ[K] L) : σ • t = t :=
      (hst σ).elim (·.2) fun h' ↦ by rw [h'.2, ← h'.1, h σ]
    exact .inl ⟨TauCeti.Algebra.IsInvariant.prod_X_sub_C_mem_lifts (G := L ≃ₐ[K] L)
        fun σ _ hy ↦ (h σ).subset (smul_mem_smul_finset hy),
      TauCeti.Algebra.IsInvariant.prod_X_sub_C_mem_lifts (G := L ≃ₐ[K] L)
        fun σ _ hy ↦ (ht σ).subset (smul_mem_smul_finset hy)⟩
  obtain ⟨τ, hτ⟩ := not_forall.mp h
  have hmove (σ : L ≃ₐ[K] L) (hσ : σ • s ≠ s) : σ • s = t :=
    ((hst σ).resolve_left fun h ↦ hσ h.1).1
  have horb : MulAction.orbit (L ≃ₐ[K] L) s = {s, t} := by
    refine Set.ext fun u ↦ ⟨?_, ?_⟩
    · rintro ⟨σ, rfl⟩
      rcases hst σ with h' | h' <;> simp [h'.1]
    · rintro (rfl | rfl)
      exacts [MulAction.mem_orbit_self (M := L ≃ₐ[K] L) u, ⟨τ, hmove τ hτ⟩]
  have hint (x : L) (hx : x ∈ s) : IsIntegral K x := by
    refine (s ∪ t).isIntegral_of_forall_smul_eq_of_mem (G := L ≃ₐ[K] L) ?_ (mem_union_left t hx)
    intro σ
    rw [smul_finset_union]
    rcases hst σ with h' | h' <;> rw [h'.1, h'.2]
    exact union_comm _ _
  have hopen : IsOpen (MulAction.stabilizer (L ≃ₐ[K] L) s : Set (L ≃ₐ[K] L)) := by
    refine (IsLocallyConstant.of_mul_eq_of_fixes (f := fun σ : L ≃ₐ[K] L ↦ σ • s)
      s hint ?_).isOpen_fiber s
    intro σ u hu
    have hu' : u ∈ MulAction.stabilizer (L ≃ₐ[K] L) s :=
      MulAction.mem_stabilizer_finset'.mpr fun y hy ↦ by rwa [AlgEquiv.smul_def, hu y hy]
    -- The fiber uses the function σ ↦ σ • s applied to the product.
    exact (mul_smul σ u s).trans
      (congrArg (fun z : Finset L ↦ σ • z) (MulAction.mem_stabilizer_iff.mp hu'))
  refine .inr ⟨fixedField (MulAction.stabilizer (L ≃ₐ[K] L) s), ?_,
    TauCeti.Algebra.IsInvariant.prod_X_sub_C_mem_lifts (G := MulAction.stabilizer (L ≃ₐ[K] L) s)
      fun σ _ hy ↦ (MulAction.mem_stabilizer_iff.mp σ.property).subset (smul_mem_smul_finset hy),
    fun σ hσ ↦ ?_⟩
  · rw [finrank_fixedField_stabilizer_of_isOpen hopen, horb, Nat.card_coe_set_eq,
      Set.ncard_pair fun h ↦ hτ ((hmove τ hτ).trans h.symm)]
  · rw [fixingSubgroup_fixedField_of_isOpen hopen, MulAction.mem_stabilizer_iff] at hσ
    have hmap : MulSemiringAction.toRingHom (L ≃ₐ[K] L) L σ = (σ : L →+* L) :=
      RingHom.ext fun x ↦ by simp [AlgEquiv.smul_def]
    rw [← hmap, s.map_prod_X_sub_C_smul, hmove σ hσ]

end Finset
