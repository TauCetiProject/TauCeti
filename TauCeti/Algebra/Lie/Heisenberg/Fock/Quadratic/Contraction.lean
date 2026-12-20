/-
Copyright (c) 2026 jcguu95. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
-- Prepared by jcguu95@gmail.com, aided by Muse Spark and Codex.
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Quadratic.Field
public import TauCeti.Algebra.Vertex.Borcherds.Basic

/-!
# Quadratic Fock commutators from finite identity contraction

A finite identity contraction gives the mixed quadratic–boson commutator as an
equality of endomorphisms for all integer modes. Its zeroth quadratic coefficient
is the existing Fock translation operator on every state. The operator comparison
uses the vacuum and stability under negative creation modes, rather than only
checking one-particle states.
-/

public section
noncomputable section
open scoped VertexOperator
open SymmetricAlgebra VertexOperator

namespace TauCeti.HeisenbergFockSpace
open TauCeti TauCeti.HeisenbergFockSpace TauCeti.HeisenbergFockSpace

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R H I : Type*} [CommRing R] [AddCommGroup H] [Module R H]

/-- A finite contraction identity gives the mixed Witt–Heisenberg commutator at all
integer modes as an equality of endomorphisms. -/
theorem weighted_quadratic_mixed [HasUniqueDiv (HeisenbergFockSpace R H)]
    (B : LinearMap.BilinForm R H) (hB : B.IsSymm)
    (s : Finset I) (c : I → R) (a b : I → H)
    (hc : ∀ h : H, ∑ i ∈ s, c i • (B h (a i) • b i + B h (b i) • a i) = h)
    (h : H) (m n : ℤ) :
    ⁅((formalVertexAxioms B hB).field
        (∑ i ∈ s, c i • (ι R (ℕ →₀ H) (Finsupp.single 0 (a i)) *
          ι R (ℕ →₀ H) (Finsupp.single 0 (b i)))))[[m]], (bosonField B h)[[n]]⁆ =
      (-n) • (bosonField B h)[[m + n - 1]] := by
  let A := formalVertexAxioms B hB
  let Q := ∑ i ∈ s, c i • (ι R (ℕ →₀ H) (Finsupp.single 0 (a i)) *
    ι R (ℕ →₀ H) (Finsupp.single 0 (b i)))
  let g := ι R (ℕ →₀ H) (Finsupp.single 0 h)
  have hsum (j : ℕ) : ∑ i ∈ s, c i •
      (B (b i) h • ι R (ℕ →₀ H) (Finsupp.single j (a i)) +
        B (a i) h • ι R (ℕ →₀ H) (Finsupp.single j (b i))) =
      ι R (ℕ →₀ H) (Finsupp.single j h) := by
    have hj := congrArg (ι R (ℕ →₀ H) ∘ₗ Finsupp.lsingle j) (hc h)
    simp only [map_sum, map_smul, map_add, LinearMap.comp_apply,
      Finsupp.lsingle_apply] at hj
    simpa only [hB.eq, add_comm] using hj
  have h0 : ((A.field Q)[[0]]) g = A.translation g := by
    have hx0 := weighted_quadratic_generator B hB s c a b h 0
    simp only [Nat.cast_zero, ↓reduceIte] at hx0
    rw [hsum 1] at hx0
    dsimp only [A, Q, g]
    rw [formalVertexAxioms_translation, Derivation.coeFn_coe, translation_ι_single]
    simpa using hx0
  have h1 : ((A.field Q)[[1]]) g = g := by
    have hx1 := weighted_quadratic_generator B hB s c a b h 1
    simp only [Nat.cast_one, Nat.one_ne_zero, ↓reduceIte] at hx1
    rw [hsum 0] at hx1
    simpa only [A, Q, g] using hx1
  have hhigh (j : ℕ) (hj : 2 ≤ j) : ((A.field Q)[[(j : ℤ)]]) g = 0 := by
    dsimp only [A, Q, g]
    rw [weighted_quadratic_generator]
    simp [show j ≠ 0 by omega, show j ≠ 1 by omega]
  have hx := A.lie_ncoeff_field_eq_sum Q g m n (N := 2) hhigh
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    Ring.choose_zero_right, Ring.choose_one_right, sub_zero, zero_add,
    one_smul, h0, h1, A.ncoeff_field_translation] at hx
  dsimp only [A, g] at hx ⊢
  rw [formalVertexAxioms_field_ι_single_zero] at hx
  rw [← add_smul, show -(m + n) + m = -n by omega] at hx
  exact hx

end TauCeti.HeisenbergFockSpace

open scoped VertexOperator
open SymmetricAlgebra VertexOperator

namespace TauCeti.HeisenbergFockSpace
open TauCeti TauCeti.HeisenbergFockSpace TauCeti.HeisenbergFockSpace

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R H I : Type*} [CommRing R] [AddCommGroup H] [Module R H]

/-- For a finite identity contraction, the zeroth quadratic field coefficient is exactly
the translation endomorphism on every Fock state. -/
theorem weighted_quadratic_translation [HasUniqueDiv (HeisenbergFockSpace R H)]
    (B : LinearMap.BilinForm R H) (hB : B.IsSymm)
    (s : Finset I) (c : I → R) (a b : I → H)
    (hc : ∀ h : H, ∑ i ∈ s, c i • (B h (a i) • b i + B h (b i) • a i) = h) :
    ((formalVertexAxioms B hB).field
        (∑ i ∈ s, c i • (ι R (ℕ →₀ H) (Finsupp.single 0 (a i)) *
          ι R (ℕ →₀ H) (Finsupp.single 0 (b i)))))[[0]] =
      (translation (R := R) (H := H) : Module.End R (HeisenbergFockSpace R H)) := by
  let A := formalVertexAxioms B hB
  let Q := ∑ i ∈ s, c i • (ι R (ℕ →₀ H) (Finsupp.single 0 (a i)) *
    ι R (ℕ →₀ H) (Finsupp.single 0 (b i)))
  let T : Module.End R (HeisenbergFockSpace R H) := translation (R := R) (H := H)
  let D : Module.End R (HeisenbergFockSpace R H) := (A.field Q)[[0]] - T
  have hcomm (n : ℤ) (h : H) : D * modeOperator B n h = modeOperator B n h * D := by
    have hx := weighted_quadratic_mixed B hB s c a b hc h 0 n
    simp only [zero_add, ncoeff_bosonField, Ring.lie_def] at hx
    have ht := translation_commutator B n h
    have heq : (A.field Q)[[0]] * modeOperator B n h -
        modeOperator B n h * (A.field Q)[[0]] = T * modeOperator B n h -
          modeOperator B n h * T := by
      dsimp only [A, Q, T]
      rw [hx, ht]
      simp [← Int.cast_smul_eq_zsmul R]
    apply sub_eq_zero.mp
    calc
      D * modeOperator B n h - modeOperator B n h * D =
          ((A.field Q)[[0]] * modeOperator B n h -
            modeOperator B n h * (A.field Q)[[0]]) -
          (T * modeOperator B n h - modeOperator B n h * T) := by
        dsimp only [D]
        rw [sub_mul, mul_sub]
        abel
      _ = 0 := by rw [heq, sub_self]
  have hT : T 1 = 0 := by
    dsimp only [T]
    rw [Derivation.coeFn_coe]
    exact translation.map_one_eq_zero
  have h1 : (1 : HeisenbergFockSpace R H) ∈ D.ker := by
    apply LinearMap.mem_ker.mpr
    dsimp only [D]
    rw [LinearMap.sub_apply, hT, sub_zero]
    have hv := A.ncoeff_field_apply_vacuum_of_nonneg Q 0 (by omega)
    simpa only [A, formalVertexAxioms_vacuum] using hv
  have hstable (n : ℤ) (_hn : n < 0) (h : H) (p : HeisenbergFockSpace R H)
      (hp : p ∈ D.ker) : modeOperator B n h p ∈ D.ker := by
    apply LinearMap.mem_ker.mpr
    have heq := LinearMap.congr_fun (hcomm n h) p
    rw [mul_apply_eq_comp, mul_apply_eq_comp] at heq
    rw [heq, LinearMap.mem_ker.mp hp, map_zero]
  have hker := eq_top_of_one_mem B D.ker h1 hstable
  have hD := LinearMap.ker_eq_top.mp hker
  dsimp only [D] at hD
  exact sub_eq_zero.mp hD

end TauCeti.HeisenbergFockSpace

