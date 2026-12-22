/-
Copyright (c) 2026 jcguu95. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
-- Prepared by jcguu95@gmail.com, aided by Muse Spark, Codex, Claude.
module

public import TauCeti.Algebra.Lie.Heisenberg.VertexAlgebra.Quadratic.Field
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

/-- The quadratic state has the identity and shifted-identity coefficients on generators. -/
theorem ncoeff_formalVertexAxioms_field_finiteQuadraticState_apply_ι_single_zero_of_contraction
    [HasUniqueDiv (HeisenbergFockSpace R H)]
    (B : LinearMap.BilinForm R H) (hB : B.IsSymm)
    (s : Finset I) (c : I → R) (a b : I → H)
    (hc : ∀ h : H, ∑ i ∈ s, c i • (B h (a i) • b i + B h (b i) • a i) = h)
    (h : H) (n : ℕ) :
    (((formalVertexAxioms B hB).field (finiteQuadraticState s c a b))[[n]])
      (ι R (ℕ →₀ H) (Finsupp.single 0 h)) =
        if n = 0 then ι R (ℕ →₀ H) (Finsupp.single 1 h)
        else if n = 1 then ι R (ℕ →₀ H) (Finsupp.single 0 h) else 0 := by
  have hj (j : ℕ) := congrArg (ι R (ℕ →₀ H) ∘ₗ Finsupp.lsingle j) (hc h)
  simp only [map_sum, map_smul, map_add, LinearMap.comp_apply,
    Finsupp.lsingle_apply] at hj
  rw [ncoeff_formalVertexAxioms_field_finiteQuadraticState_apply_ι_single_zero]
  split_ifs
  · simpa only [hB.eq, add_comm] using hj 1
  · simpa only [hB.eq, add_comm] using hj 0
  · simp

/-- A finite contraction identity gives the mixed Witt–Heisenberg commutator at all
integer modes as an equality of endomorphisms. -/
theorem lie_ncoeff_formalVertexAxioms_field_finiteQuadraticState_bosonField [HasUniqueDiv
  (HeisenbergFockSpace R H)]
    (B : LinearMap.BilinForm R H) (hB : B.IsSymm)
    (s : Finset I) (c : I → R) (a b : I → H)
    (hc : ∀ h : H, ∑ i ∈ s, c i • (B h (a i) • b i + B h (b i) • a i) = h)
    (h : H) (m n : ℤ) :
    ⁅((formalVertexAxioms B hB).field
        (finiteQuadraticState s c a b))[[m]], (bosonField B h)[[n]]⁆ =
      (-n) • (bosonField B h)[[m + n - 1]] := by
  let A := formalVertexAxioms B hB
  let Q := finiteQuadraticState s c a b
  let g := ι R (ℕ →₀ H) (Finsupp.single 0 h)
  have h0 : ((A.field Q)[[0]]) g = A.translation g := by
    dsimp only [A, Q, g]
    rw [formalVertexAxioms_translation, Derivation.coeFn_coe, translation_ι_single]
    simpa using
      ncoeff_formalVertexAxioms_field_finiteQuadraticState_apply_ι_single_zero_of_contraction B hB
      s c a b hc h 0
  have h1 : ((A.field Q)[[1]]) g = g := by
    simpa only [A, Q, g, Nat.cast_one, Nat.one_ne_zero, ↓reduceIte] using
      ncoeff_formalVertexAxioms_field_finiteQuadraticState_apply_ι_single_zero_of_contraction B hB
        s c a b hc h 1
  have hhigh (j : ℕ) (hj : 2 ≤ j) : ((A.field Q)[[(j : ℤ)]]) g = 0 := by
    dsimp only [A, Q, g]
    rw [ncoeff_formalVertexAxioms_field_finiteQuadraticState_apply_ι_single_zero_of_contraction B
      hB s c a b hc]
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
theorem ncoeff_zero_formalVertexAxioms_field_finiteQuadraticState [HasUniqueDiv
  (HeisenbergFockSpace R H)]
    (B : LinearMap.BilinForm R H) (hB : B.IsSymm)
    (s : Finset I) (c : I → R) (a b : I → H)
    (hc : ∀ h : H, ∑ i ∈ s, c i • (B h (a i) • b i + B h (b i) • a i) = h) :
    ((formalVertexAxioms B hB).field
        (finiteQuadraticState s c a b))[[0]] =
      (translation (R := R) (H := H) : Module.End R (HeisenbergFockSpace R H)) := by
  apply eq_of_apply_one_eq_of_creation_commutator_eq B
  · have hv := (formalVertexAxioms B hB).ncoeff_field_apply_vacuum_of_nonneg
      (finiteQuadraticState s c a b) 0 (by omega)
    simpa only [formalVertexAxioms_vacuum, Derivation.coeFn_coe,
      translation.map_one_eq_zero] using hv
  · intro n _ h
    have hx := lie_ncoeff_formalVertexAxioms_field_finiteQuadraticState_bosonField B hB s c a b hc
      h 0 n
    simp only [zero_add, ncoeff_bosonField, Ring.lie_def] at hx
    rw [hx, translation_commutator]
    simp only [← Int.cast_smul_eq_zsmul R, Int.cast_neg]

end TauCeti.HeisenbergFockSpace

