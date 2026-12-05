/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95

The zero-level oscillator and normal-ordered field formulas are based on Fedor K. Popov
and Leonardo Rastelli, VOA/Examples/HeisenbergFock.lean and HeisenbergVertex.lean,
revision faedf8eb9e3fe275d3ac09e645aac694e496e965. The complete identification below
is derived from these formulas using the native reconstruction and generation APIs.
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.VertexAlgebra
public import TauCeti.Algebra.Vertex.Commutative
import Mathlib.Algebra.Module.Rat

/-!
# The zero-form Heisenberg vertex algebra

The Heisenberg vertex algebra for the zero bilinear form is commutative: every mode acts by
multiplication by its value on the vacuum. Consequently all nonnegative products vanish and
the `(-1)` product is the symmetric-algebra multiplication. These statements retain the
native reconstruction's additive torsion-freeness assumption and need no rational algebra,
finite dimension or nondegeneracy.

When the Fock algebra is a rational algebra, its complete state-field map is the existing
differential-algebra vertex algebra for the creation translation derivation. This additional
rational structure is needed to state that existing construction, not for the preceding
zero-form product statements. This supplies the zero-form check in AffineLieAlgebras A7.1.
-/

public section

noncomputable section

open scoped VertexOperator
open SymmetricAlgebra VertexOperator

namespace TauCeti.HeisenbergFockSpace

variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H]

private theorem mulLeft_comp_ncoeff_bosonField_zero (h : H)
    (b : HeisenbergFockSpace R H) (n : ℤ) :
    LinearMap.mulLeft R b ∘ₗ (bosonField (0 : LinearMap.BilinForm R H) h)[[n]] =
      (bosonField (0 : LinearMap.BilinForm R H) h)[[n]] ∘ₗ LinearMap.mulLeft R b := by
  rw [ncoeff_bosonField]
  cases n with
  | ofNat n =>
    cases n with
    | zero => simp
    | succ j =>
      have hz : annihilation (0 : LinearMap.BilinForm R H) j h = 0 :=
        derivation_ext fun v ↦ by simp
      simp [modeOperator_natCast_add_one, hz]
  | negSucc j =>
    rw [modeOperator_negSucc]
    ext p
    simp [LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_left_comm]

section Products

variable [HasUniqueDiv (HeisenbergFockSpace R H)]

private theorem mulLeft_comp_ncoeff_field_zero (a b : HeisenbergFockSpace R H) (n : ℤ) :
    LinearMap.mulLeft R b ∘ₗ
        ((formalVertexAxioms (0 : LinearMap.BilinForm R H) (by simp)).field a)[[n]] =
      ((formalVertexAxioms (0 : LinearMap.BilinForm R H) (by simp)).field a)[[n]] ∘ₗ
        LinearMap.mulLeft R b := by
  let A := formalVertexAxioms (0 : LinearMap.BilinForm R H) (by simp)
  have ha : a ∈ FormalVertexAxioms.VertexSubalgebra.adjoin A
      (Set.range fun h : H ↦ ι R (ℕ →₀ H) (Finsupp.single 0 h)) := by
    rw [adjoin_range_ι_single_zero_eq_top]
    exact Set.mem_univ a
  refine FormalVertexAxioms.VertexSubalgebra.adjoin_induction (A := A)
    (p := fun v _ ↦ ∀ b n, LinearMap.mulLeft R b ∘ₗ (A.field v)[[n]] =
      (A.field v)[[n]] ∘ₗ LinearMap.mulLeft R b) ?_ ?_ ?_ ?_ ?_ ha b n
  · rintro _ ⟨h, rfl⟩ b n
    simpa [A] using mulLeft_comp_ncoeff_bosonField_zero h b n
  · intro b n
    simp only [A.ncoeff_field_vacuum]
    split_ifs <;> simp [Module.End.one_eq_id]
  · intro v w _ _ ihv ihw b n
    simp only [map_add, Pi.add_apply, LinearMap.comp_add, LinearMap.add_comp, ihv b n, ihw b n]
  · intro r v _ ihv b n
    simp only [map_smul, Pi.smul_apply, LinearMap.comp_smul, LinearMap.smul_comp, ihv b n]
  · intro m v w _ _ ihv ihw b n
    simp only [A.field_ncoeff_apply]
    exact comp_ncoeff_nthProduct (LinearMap.mulLeft R b) (ihv b) (ihw b) m n

/-- Every zero-form Heisenberg mode is multiplication by its value on the vacuum. -/
theorem ncoeff_formalVertexAxioms_zero_apply (a b : HeisenbergFockSpace R H) (n : ℤ) :
    (((formalVertexAxioms (0 : LinearMap.BilinForm R H) (by simp)).field a)[[n]]) b =
      (((formalVertexAxioms (0 : LinearMap.BilinForm R H) (by simp)).field a)[[n]]) 1 * b := by
  simpa [LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_comm] using
    (LinearMap.congr_fun (mulLeft_comp_ncoeff_field_zero a b n) 1).symm

/-- All nonnegative products of arbitrary states vanish when the Heisenberg form is zero. -/
@[simp]
theorem ncoeff_formalVertexAxioms_zero_apply_of_nonneg (a b : HeisenbergFockSpace R H)
    (n : ℤ) (hn : 0 ≤ n) :
    (((formalVertexAxioms (0 : LinearMap.BilinForm R H) (by simp)).field a)[[n]]) b = 0 := by
  let A := formalVertexAxioms (0 : LinearMap.BilinForm R H) (by simp)
  have h : ((A.field a)[[n]]) 1 = 0 := by
    simpa [A] using A.ncoeff_field_apply_vacuum_of_nonneg a n hn
  rw [ncoeff_formalVertexAxioms_zero_apply, h, zero_mul]

/-- The `(-1)` product in the zero-form Heisenberg vertex algebra is ordinary multiplication. -/
@[simp]
theorem ncoeff_neg_one_formalVertexAxioms_zero_apply (a b : HeisenbergFockSpace R H) :
    (((formalVertexAxioms (0 : LinearMap.BilinForm R H) (by simp)).field a)[[-1]]) b =
      a * b := by
  let A := formalVertexAxioms (0 : LinearMap.BilinForm R H) (by simp)
  have h : ((A.field a)[[-1]]) 1 = a := by
    simpa [A] using A.ncoeff_neg_one_field_apply_vacuum a
  rw [ncoeff_formalVertexAxioms_zero_apply, h]

end Products

section Rational

variable [Algebra ℚ (HeisenbergFockSpace R H)]

attribute [local instance] HasUniqueDiv.of_module_rat

/-- On rational Fock algebras the zero-form Heisenberg construction is the complete
differential-algebra vertex algebra of its creation translation derivation. -/
theorem formalVertexAxioms_zero_eq_translation :
    formalVertexAxioms (0 : LinearMap.BilinForm R H) (by simp) =
      (translation (R := R) (H := H)).formalVertexAxioms := by
  apply FormalVertexAxioms.ext
  apply LinearMap.ext
  intro a
  apply VertexOperator.ext_ncoeff
  intro n
  apply LinearMap.ext
  intro b
  rcases le_or_gt 0 n with hn | hn
  · simp [hn]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) - 1 := ⟨(-n - 1).toNat, by omega⟩
    let A := formalVertexAxioms (0 : LinearMap.BilinForm R H) (by simp)
    have h : ((A.field a)[[-(k : ℤ) - 1]]) 1 =
        (k.factorial : ℚ)⁻¹ • (A.translation ^ k) a := by
      simpa [A] using A.ncoeff_field_apply_vacuum_neg a k
    rw [ncoeff_formalVertexAxioms_zero_apply, h,
      Derivation.ncoeff_formalVertexAxioms_field_neg, LinearMap.mulLeft_apply]
    simp only [A, formalVertexAxioms_translation]

end Rational

end TauCeti.HeisenbergFockSpace
