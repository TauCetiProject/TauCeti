/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.VertexAlgebra.Basic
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
zero-form product statements.

The zero-form native vertex morphisms are exactly Fock algebra homomorphisms
intertwining translation, by `formalVertexAxiomsZeroHomEquiv`. This correspondence
retains only the native `HasUniqueDiv` premise and does not require rational scalars.
The two coercion lemmas expose the original vertex state map and the supplied
algebra state map in the forward and inverse directions.


The zero-level oscillator and normal-ordered field formulas are based on Fedor K. Popov
and Leonardo Rastelli, VOA/Examples/HeisenbergFock.lean and HeisenbergVertex.lean,
revision faedf8eb9e3fe275d3ac09e645aac694e496e965. The complete identification below
is derived from these formulas using the native reconstruction and generation APIs.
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

/-- At zero bilinear form, every pair of free boson fields has locality order zero. -/
theorem isLocalOfOrder_bosonField_zero (h k : H) :
    (bosonField (0 : LinearMap.BilinForm R H) h).IsLocalOfOrder
      (bosonField (0 : LinearMap.BilinForm R H) k) 0 := by
  apply isLocalOfOrder_zero_iff.2
  intro m n
  rw [commute_iff_eq, ← sub_eq_zero, ncoeff_bosonField, ncoeff_bosonField,
    modeOperator_commutator _ LinearMap.BilinForm.isSymm_zero]
  simp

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

/-- Every two zero-form Fock states have commuting fields. -/
theorem isLocalOfOrder_formalVertexAxioms_field_zero
    (a b : HeisenbergFockSpace R H) :
    ((formalVertexAxioms (0 : LinearMap.BilinForm R H) (by simp)).field a).IsLocalOfOrder
      ((formalVertexAxioms (0 : LinearMap.BilinForm R H) (by simp)).field b) 0 := by
  let A := formalVertexAxioms (0 : LinearMap.BilinForm R H) (by simp)
  change (A.field a).IsLocalOfOrder (A.field b) 0
  apply isLocalOfOrder_zero_iff.2
  intro m n
  apply (commute_iff_eq _ _).2
  apply LinearMap.ext
  intro q
  change ((A.field a)[[m]]) (((A.field b)[[n]]) q) =
    ((A.field b)[[n]]) (((A.field a)[[m]]) q)
  have ha (x) : ((A.field a)[[m]]) x = ((A.field a)[[m]]) 1 * x :=
    ncoeff_formalVertexAxioms_zero_apply a x m
  have hb (x) : ((A.field b)[[n]]) x = ((A.field b)[[n]]) 1 * x :=
    ncoeff_formalVertexAxioms_zero_apply b x n
  rw [ha (((A.field b)[[n]]) q), hb (((A.field a)[[m]]) q), ha q, hb q]
  ring

end Products

section ZeroHom

variable {H' : Type*} [AddCommGroup H'] [Module R H']
  [HasUniqueDiv (HeisenbergFockSpace R H)] [HasUniqueDiv (HeisenbergFockSpace R H')]

private theorem map_zero_field_of_translation
    (φ : HeisenbergFockSpace R H →ₐ[R] HeisenbergFockSpace R H')
    (hφ : ∀ p, φ (translation p) = translation (φ p))
    (p q : HeisenbergFockSpace R H) (n : ℤ) :
    φ ((((formalVertexAxioms (0 : LinearMap.BilinForm R H) ⟨fun _ _ ↦ by simp⟩).field p)[[n]]) q) =
      (((formalVertexAxioms (0 : LinearMap.BilinForm R H') ⟨fun _ _ ↦ by simp⟩).field (φ p))[[n]])
        (φ q) := by
  rcases le_or_gt 0 n with hn | hn
  · simp only [ncoeff_formalVertexAxioms_zero_apply_of_nonneg _ _ _ hn, map_zero]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) - 1 := ⟨(-n - 1).toNat, by omega⟩
    conv_lhs => rw [ncoeff_formalVertexAxioms_zero_apply, map_mul]
    conv_rhs => rw [ncoeff_formalVertexAxioms_zero_apply]
    congr 1
    apply (nsmul_right_inj k.factorial_ne_zero).mp
    rw [← map_nsmul]
    let A := formalVertexAxioms (0 : LinearMap.BilinForm R H) ⟨fun _ _ ↦ by simp⟩
    let A' := formalVertexAxioms (0 : LinearMap.BilinForm R H') ⟨fun _ _ ↦ by simp⟩
    have hp := A.factorial_smul_ncoeff_field_apply_vacuum p k
    have hp' := A'.factorial_smul_ncoeff_field_apply_vacuum (φ p) k
    rw [formalVertexAxioms_vacuum, formalVertexAxioms_translation] at hp hp'
    rw [hp, hp']
    simpa [FunLike.coe_pow_eq_iterate] using (Function.Semiconj.iterate_right hφ k).eq p

/-- Morphisms of zero-form Heisenberg vertex algebras are exactly Fock algebra homomorphisms
intertwining translation. The canonical reconstruction needs only uniqueness of
additive division. -/
def formalVertexAxiomsZeroHomEquiv :
    (formalVertexAxioms (0 : LinearMap.BilinForm R H) ⟨fun _ _ ↦ by simp⟩).Hom
      (formalVertexAxioms (0 : LinearMap.BilinForm R H') ⟨fun _ _ ↦ by simp⟩) ≃
        {φ : HeisenbergFockSpace R H →ₐ[R] HeisenbergFockSpace R H' //
          ∀ p, φ (translation p) = translation (φ p)} where
  toFun f :=
    ⟨AlgHom.ofLinearMap (f : HeisenbergFockSpace R H →ₗ[R] HeisenbergFockSpace R H')
      (by simpa only [formalVertexAxioms_vacuum,
        FormalVertexAxioms.Hom.coe_toLinearMap] using f.map_vacuum)
      (fun p q ↦ by
        simpa only [ncoeff_neg_one_formalVertexAxioms_zero_apply,
          FormalVertexAxioms.Hom.coe_toLinearMap] using
          f.map_ncoeff_field_apply p q (-1)),
      fun p ↦ by
        change f.toLinearMap (translation p) = translation (f.toLinearMap p)
        simpa only [formalVertexAxioms_translation,
          FormalVertexAxioms.Hom.coe_toLinearMap, Derivation.coeFn_coe] using f.map_translation p⟩
  invFun φ :=
    { toLinearMap := φ.val.toLinearMap
      map_vacuum' := by simp
      map_ncoeff_field_apply' := map_zero_field_of_translation φ.val φ.property }
  left_inv f := FormalVertexAxioms.Hom.ext fun _ ↦ rfl
  right_inv φ := Subtype.ext (AlgHom.ext fun _ ↦ rfl)

/-- The inverse correspondence has the supplied algebra homomorphism as its state map. -/
@[simp]
theorem coe_formalVertexAxiomsZeroHomEquiv_symm
    (φ : {φ : HeisenbergFockSpace R H →ₐ[R] HeisenbergFockSpace R H' //
      ∀ p, φ (translation p) = translation (φ p)}) :
    ⇑(formalVertexAxiomsZeroHomEquiv.symm φ) = φ.val := (rfl)

/-- The forward correspondence has the original vertex morphism as its state map. -/
@[simp]
theorem coe_formalVertexAxiomsZeroHomEquiv
    (f : (formalVertexAxioms (0 : LinearMap.BilinForm R H) ⟨fun _ _ ↦ by simp⟩).Hom
      (formalVertexAxioms (0 : LinearMap.BilinForm R H') ⟨fun _ _ ↦ by simp⟩)) :
    ⇑(formalVertexAxiomsZeroHomEquiv f).val = f := by
  simpa only [FormalVertexAxioms.Hom.coe_toLinearMap] using
    (show ⇑(formalVertexAxiomsZeroHomEquiv f).val = ⇑f.toLinearMap from rfl)

end ZeroHom


section Rational

variable [Algebra ℚ (HeisenbergFockSpace R H)]

attribute [local instance] HasUniqueDiv.of_module_rat

/-- On rational Fock algebras the zero-form Heisenberg construction is the complete
differential-algebra vertex algebra of its creation translation derivation. -/
theorem formalVertexAxioms_zero_eq_formalVertexAxioms_translation :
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
