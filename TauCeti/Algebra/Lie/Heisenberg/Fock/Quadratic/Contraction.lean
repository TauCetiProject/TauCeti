/-
Copyright (c) 2026 jcguu95. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
-- Prepared by jcguu95@gmail.com, aided by Muse Spark, Codex, Claude.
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

/-- Fock endomorphisms agree if they agree on the vacuum and have the same commutators
with every negative creation mode. -/
theorem eq_of_apply_one_eq_of_creation_commutator_eq (B : LinearMap.BilinForm R H)
    (f g : Module.End R (HeisenbergFockSpace R H)) (h1 : f 1 = g 1)
    (hc : ∀ n < 0, ∀ h : H,
      f * modeOperator B n h - modeOperator B n h * f =
        g * modeOperator B n h - modeOperator B n h * g) : f = g := by
  let D := f - g
  have hcomm (n : ℤ) (hn : n < 0) (h : H) :
      D * modeOperator B n h = modeOperator B n h * D := by
    apply sub_eq_zero.mp
    calc
      D * modeOperator B n h - modeOperator B n h * D =
          (f * modeOperator B n h - modeOperator B n h * f) -
            (g * modeOperator B n h - modeOperator B n h * g) := by
        dsimp only [D]
        rw [sub_mul, mul_sub]
        abel
      _ = 0 := by rw [hc n hn h, sub_self]
  have hker : (1 : HeisenbergFockSpace R H) ∈ D.ker := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, h1, sub_self]
  have hstable (n : ℤ) (hn : n < 0) (h : H) (p : HeisenbergFockSpace R H)
      (hp : p ∈ D.ker) : modeOperator B n h p ∈ D.ker := by
    apply LinearMap.mem_ker.mpr
    have heq := LinearMap.congr_fun (hcomm n hn h) p
    rw [mul_apply_eq_comp, mul_apply_eq_comp] at heq
    rw [heq, LinearMap.mem_ker.mp hp, map_zero]
  have hz := LinearMap.ker_eq_top.mp (eq_top_of_one_mem B D.ker hker hstable)
  exact sub_eq_zero.mp hz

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
  apply eq_of_apply_one_eq_of_creation_commutator_eq B
  · have hv := (formalVertexAxioms B hB).ncoeff_field_apply_vacuum_of_nonneg
      (∑ i ∈ s, c i • (ι R (ℕ →₀ H) (Finsupp.single 0 (a i)) *
        ι R (ℕ →₀ H) (Finsupp.single 0 (b i)))) 0 (by omega)
    simpa only [formalVertexAxioms_vacuum, Derivation.coeFn_coe,
      translation.map_one_eq_zero] using hv
  · intro n _ h
    have hx := weighted_quadratic_mixed B hB s c a b hc h 0 n
    simp only [zero_add, ncoeff_bosonField, Ring.lie_def] at hx
    rw [hx, translation_commutator]
    simp only [← Int.cast_smul_eq_zsmul R, Int.cast_neg]

end TauCeti.HeisenbergFockSpace

