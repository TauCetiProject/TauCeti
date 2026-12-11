/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.ModularForms.Newforms.Hecke.Charpoly

/-!
# Checks for the Hecke characteristic polynomials of newspaces

* A zero-dimensional newspace `S_k(N, χ)ⁿᵉʷ` has no newforms, so the characteristic polynomial
  `∏_f (X - aₙ(f))` of every `Tₙ` on it (`TauCeti.charpoly_heckeTCuspNewCharEnd`) is the empty
  product `1`. This happens at level one and weight four, where `S₄(SL(2, ℤ)) = 0`.
-/

public section

open Polynomial UpperHalfPlane CongruenceSubgroup HeckeRing.GL2 Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace TauCeti.Examples.NewspaceCharpoly

/-- On a zero-dimensional newspace the characteristic polynomial of `Tₙ` is `1`. -/
example {N : ℕ} [NeZero N] {k : ℤ} (χ : (ZMod N)ˣ →* ℂˣ) (n : ℕ+)
    [Fintype {f : Newform N k // f.χ = χ}]
    (h : Module.finrank ℂ ((cuspFormsNew N k).comap (cuspFormCharSpace k χ).subtype) = 0) :
    (heckeTCuspNewCharEnd k χ n).charpoly = 1 := by
  rw [Newform.finrank_cuspFormsNew_comap_cuspFormCharSpace, Nat.card_eq_fintype_card,
    Fintype.card_eq_zero_iff] at h
  rw [charpoly_heckeTCuspNewCharEnd, Finset.univ_eq_empty, Finset.prod_empty]

/-- At level one and weight four there are no newforms, so the characteristic polynomial of `Tₙ` on
the newspace is `1`. -/
example (χ : (ZMod 1)ˣ →* ℂˣ) (n : ℕ+) : (heckeTCuspNewCharEnd 4 χ n).charpoly = 1 := by
  have hΓ : (Gamma1 1).index = 1 := by
    rw [show Gamma1 1 = ⊤ from top_unique (Gamma_one_top ▸ Gamma_le_Gamma1 1),
      Subgroup.index_top]
  have : IsEmpty {f : Newform 1 4 // f.χ = χ} := ⟨fun f ↦ by
    have h₁ := f.val.qExpansion_coeff_one
    rw [CuspForm.eq_zero_of_mul_index_lt_twelve (Γ := Gamma1 1) (by rw [hΓ]; norm_num)
      f.val.toCuspForm, FunLike.coe_zero, qExpansion_zero, map_zero] at h₁
    exact zero_ne_one h₁⟩
  have : Fintype {f : Newform 1 4 // f.χ = χ} := Fintype.ofIsEmpty
  rw [charpoly_heckeTCuspNewCharEnd, Finset.univ_eq_empty, Finset.prod_empty]

end TauCeti.Examples.NewspaceCharpoly
