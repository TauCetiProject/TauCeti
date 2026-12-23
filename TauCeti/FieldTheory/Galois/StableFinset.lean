/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.BigOperators
public import TauCeti.Algebra.Polynomial.Lifts
public import TauCeti.FieldTheory.Galois.FixedField
import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Products of linear factors over Galois-stable finite sets

Let `L / K` be a field extension and let `s` be a finite subset of `L`. This file says when the
polynomial `∏ y ∈ s, (X - y)` has its coefficients in a smaller field. An automorphism `σ` of
`L / K` sends this polynomial to the product over `σ • s` (`Finset.map_prod_X_sub_C_smul`). So
the coefficients lie in the fixed field of each group of automorphisms that maps `s` to itself,
and they lie in `K` when `L / K` is Galois and every automorphism maps `s` to itself.

For a Galois extension, of any degree, and a pair `{s, t}` of finite sets that the Galois group
permutes, there are two cases. Either both products have coefficients in `K`, or the product
over `s` has coefficients in a subextension `E` of degree two, and each automorphism that moves
`E` sends it to the product over `t`. For two complementary sets of roots of odd cardinality of
a separable polynomial, these are the two kinds of odd factorization: two factors over `K`, or
two factors that are conjugate over a quadratic extension.

## Main results

* `Finset.prod_X_sub_C_mem_lifts_fixedField`: if every element of a group `U` of automorphisms
  maps `s` to itself, the product over `s` has coefficients in the fixed field of `U`.
* `Finset.prod_X_sub_C_mem_lifts_of_forall_smul_eq`: for a Galois extension, if every
  automorphism maps `s` to itself, the product over `s` has coefficients in `K`.
* `Finset.prod_X_sub_C_mem_lifts_or_exists_finrank_eq_two`: for a pair `{s, t}` that the Galois
  group of a Galois extension permutes, either both products have coefficients in `K`, or the
  product over `s` has coefficients in a quadratic subextension and is conjugate to the product
  over `t`.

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

/-- If every element of a group `U` of automorphisms of `L / K` maps `s` to itself, then the
product of `X - y` over `s` has its coefficients in the fixed field of `U`. -/
theorem prod_X_sub_C_mem_lifts_fixedField (s : Finset L) {U : Subgroup (L ≃ₐ[K] L)}
    (hs : ∀ σ ∈ U, σ • s = s) : ∏ y ∈ s, (X - C y) ∈ lifts (algebraMap (fixedField U) L) := by
  refine mem_lifts_of_forall_map_eq (S := (fun σ : L ≃ₐ[K] L ↦ (σ : L →+* L)) '' (U : Set _))
    (fun c hc ↦ ⟨⟨c, (mem_fixedField_iff _ _).mpr fun σ hσ ↦ hc _ ⟨σ, hσ, rfl⟩⟩, rfl⟩) ?_
  rintro _ ⟨σ, hσ, rfl⟩
  rw [s.map_prod_X_sub_C_smul, hs σ hσ]

/-- For a Galois extension `L / K`, if every automorphism maps `s` to itself, then the product
of `X - y` over `s` has its coefficients in `K`. -/
theorem prod_X_sub_C_mem_lifts_of_forall_smul_eq [IsGalois K L] (s : Finset L)
    (hs : ∀ σ : L ≃ₐ[K] L, σ • s = s) : ∏ y ∈ s, (X - C y) ∈ lifts (algebraMap K L) := by
  have h := s.prod_X_sub_C_mem_lifts_fixedField (U := ⊤) fun σ _ ↦ hs σ
  rw [lifts_iff_coeff_lifts] at h ⊢
  intro n
  obtain ⟨⟨c, hc⟩, rfl⟩ := h n
  rw [InfiniteGalois.fixedField_bot] at hc
  exact mem_bot.mp hc

/-- **A Galois-stable pair of finite sets.** Let `L / K` be a Galois extension, of any degree,
and let `s` and `t` be finite subsets of `L` such that each automorphism either maps `s` to `s`
and `t` to `t`, or exchanges `s` and `t`. Then either the products of `X - y` over `s` and over
`t` both have their coefficients in `K`, or there is an intermediate field `E` of degree two over
`K` such that the product over `s` has its coefficients in `E` and each automorphism that does
not fix `E` pointwise sends it to the product over `t`. -/
theorem prod_X_sub_C_mem_lifts_or_exists_finrank_eq_two [IsGalois K L]
    (s t : Finset L) (hst : ∀ σ : L ≃ₐ[K] L, σ • s = s ∧ σ • t = t ∨ σ • s = t ∧ σ • t = s) :
    (∏ y ∈ s, (X - C y) ∈ lifts (algebraMap K L) ∧
      ∏ y ∈ t, (X - C y) ∈ lifts (algebraMap K L)) ∨
    ∃ E : IntermediateField K L, finrank K E = 2 ∧ ∏ y ∈ s, (X - C y) ∈ lifts (algebraMap E L) ∧
      ∀ σ : L ≃ₐ[K] L, σ ∉ E.fixingSubgroup →
        (∏ y ∈ s, (X - C y)).map (σ : L →+* L) = ∏ y ∈ t, (X - C y) := by
  by_cases h : ∀ σ : L ≃ₐ[K] L, σ • s = s
  · refine .inl ⟨s.prod_X_sub_C_mem_lifts_of_forall_smul_eq h,
      t.prod_X_sub_C_mem_lifts_of_forall_smul_eq fun σ ↦ ?_⟩
    exact (hst σ).elim (·.2) fun h' ↦ by rw [h'.2, ← h'.1, h σ]
  obtain ⟨τ, hτ⟩ := not_forall.mp h
  have hmove (σ : L ≃ₐ[K] L) (hσ : σ • s ≠ s) : σ • s = t :=
    ((hst σ).resolve_left fun h ↦ hσ h.1).1
  have horb : MulAction.orbit (L ≃ₐ[K] L) s = {s, t} := by
    refine Set.ext fun u ↦ ⟨?_, ?_⟩
    · rintro ⟨σ, rfl⟩
      rcases hst σ with h' | h' <;> simp [h'.1]
    · rintro (rfl | rfl)
      exacts [MulAction.mem_orbit_self (M := L ≃ₐ[K] L) u, ⟨τ, hmove τ hτ⟩]
  have : FiniteDimensional K (adjoin K (s : Set L)) :=
    finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  have hopen : IsOpen (MulAction.stabilizer (L ≃ₐ[K] L) s : Set (L ≃ₐ[K] L)) :=
    Subgroup.isOpen_mono (fun σ hσ ↦ (image_congr fun y hy ↦ (mem_fixingSubgroup_iff _ _).mp hσ y
      (subset_adjoin K _ hy)).trans s.image_id) (adjoin K (s : Set L)).fixingSubgroup_isOpen
  refine .inr ⟨fixedField (MulAction.stabilizer (L ≃ₐ[K] L) s), ?_,
    s.prod_X_sub_C_mem_lifts_fixedField fun _ ↦ MulAction.mem_stabilizer_iff.mp, fun σ hσ ↦ ?_⟩
  · rw [finrank_fixedField_stabilizer_of_isOpen hopen, horb, Nat.card_coe_set_eq,
      Set.ncard_pair fun h ↦ hτ ((hmove τ hτ).trans h.symm)]
  · rw [fixingSubgroup_fixedField_of_isOpen hopen, MulAction.mem_stabilizer_iff] at hσ
    rw [s.map_prod_X_sub_C_smul, hmove σ hσ]

end Finset
