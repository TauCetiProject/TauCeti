/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
Source work aided by Muse Spark and Codex.
-/
module

public import TauCeti.Algebra.Vertex.Comparison.Fields
public import TauCeti.Algebra.Vertex.Module.Hom
public import Mathlib.RingTheory.Binomial

/-!
# Full exponent-indexed weak-module transport

Regular coefficient families satisfying the exponent-indexed vacuum and complete
Jacobi laws are equivalent to existing native weak modules. All integer indices
are retained. The comparison neither truncates the Jacobi identity nor assumes
finite support of each infinite sum. Morphisms keep their underlying linear maps.

We deeply thank Fedor K. Popov and Leonardo Rastelli for the original Lean VOA
work and mathematical foundations. Their maintained source motivated this exact
normalization and the complete object and morphism comparison.
-/

@[expose] public section
noncomputable section

namespace TauCeti.VertexCoefficientComparison

open scoped VertexOperator BigOperators

variable {V M : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M]

/-- Complex binomial scalars act by the corresponding integer coefficients. -/
theorem signed_choose_smul (n : ℤ) (k : ℕ) (x : M) :
    (((k : ℤ).negOnePow : ℂ) * Ring.choose (n : ℂ) k) • x =
      ((-1 : ℤ) ^ k * Ring.choose n k) • x := by
  have hc : Ring.choose (n : ℂ) k = ((Ring.choose n k : ℤ) : ℂ) :=
    (Ring.map_choose (Int.castRingHom ℂ) n k).symm
  rw [Int.cast_negOnePow_natCast, hc]
  have hs : (((-1 : ℤ) ^ k * Ring.choose n k : ℤ) : ℂ) =
      (-1 : ℂ) ^ k * ((Ring.choose n k : ℤ) : ℂ) := by
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [← hs, Int.cast_smul_eq_zsmul]

/-- A sum supported on nonnegative integers is exactly its natural-index sum. -/
theorem finsum_nonneg_indices (g : ℕ → M) (F : ℤ → M)
    (hF0 : ∀ p : ℤ, p < 0 → F p = 0)
    (hFg : ∀ j : ℕ, F (j : ℤ) = g j) :
    (∑ᶠ j : ℕ, g j) = ∑ᶠ p : ℤ, F p := by
  have hinj : Function.Injective (fun j : ℕ => (j : ℤ)) :=
    fun a b h => by simpa using h
  have hsub : Function.support F ⊆ Set.range (fun j : ℕ => (j : ℤ)) := by
    intro p hp
    rw [Function.mem_support] at hp
    rcases lt_or_ge p 0 with hlt | hge
    · exact absurd (hF0 p hlt) hp
    · exact ⟨p.toNat, by simp [Int.toNat_of_nonneg hge]⟩
  calc
    (∑ᶠ j : ℕ, g j) = ∑ᶠ j : ℕ, F (j : ℤ) :=
      finsum_congr fun j => (hFg j).symm
    _ = ∑ᶠ p ∈ Set.range (fun j : ℕ => (j : ℤ)), F p :=
      (finsum_mem_range hinj).symm
    _ = ∑ᶠ p ∈ Set.univ, F p := by
      apply finsum_mem_inter_support_eq
      rw [Set.univ_inter, Set.inter_eq_right.mpr hsub]
    _ = ∑ᶠ p : ℤ, F p := finsum_mem_univ F

/-- The exact exponent-indexed vacuum condition. -/
def HasExponentVacuum (A : FormalVertexAxioms ℂ V) (Y : StateCoefficients ℂ V M) : Prop :=
  ∀ j : ℤ, Y A.vacuum j = if j = 0 then 1 else 0

/-- The full exponent-indexed Jacobi identity, with every integer upper index. -/
def HasExponentJacobi (A : FormalVertexAxioms ℂ V) (Y : StateCoefficients ℂ V M) : Prop :=
  ∀ (a b : V) (x : M) (n m r : ℤ),
    (∑ᶠ i : ℤ, ((i.negOnePow : ℂ) *
      (if 0 ≤ i then Ring.choose (n : ℂ) i.toNat else 0)) •
      (Y a (-(n + m - i) - 1) (Y b (-(r + i) - 1) x) -
       (n.negOnePow : ℂ) • Y b (-(n + r - i) - 1) (Y a (-(m + i) - 1) x))) =
    ∑ᶠ i : ℤ, (if 0 ≤ i then Ring.choose (m : ℂ) i.toNat else 0) •
      Y (((A.field a)[[n + i]]) b) (-(m + r - i) - 1) x

/-- Complete Jacobi normalization; support reindexing does not distribute infinite sums. -/
theorem moduleJacobi_normalization (A : FormalVertexAxioms ℂ V)
    (Y : StateCoefficients ℂ V M) (a b : V) (x : M) (m n r : ℤ) :
    ((∑ᶠ i : ℤ, ((i.negOnePow : ℂ) *
      (if 0 ≤ i then Ring.choose (n : ℂ) i.toNat else 0)) •
      (Y a (-(n + m - i) - 1) (Y b (-(r + i) - 1) x) -
       (n.negOnePow : ℂ) • Y b (-(n + r - i) - 1) (Y a (-(m + i) - 1) x))) =
     ∑ᶠ i : ℤ, (if 0 ≤ i then Ring.choose (m : ℂ) i.toNat else 0) •
      Y (((A.field a)[[n + i]]) b) (-(m + r - i) - 1) x) ↔
    ((∑ᶠ i : ℕ, (Ring.choose m i : ℤ) •
      Y (((A.field a)[[n + i]]) b) (-(m + r - i) - 1) x) =
     ∑ᶠ i : ℕ, ((-1 : ℤ) ^ i * Ring.choose n i) •
      (Y a (-(m + n - i) - 1) (Y b (-(r + i) - 1) x) -
       (n.negOnePow : ℤ) • Y b (-(n + r - i) - 1) (Y a (-(m + i) - 1) x))) := by
  have hI :
      (∑ᶠ i : ℕ, (Ring.choose m i : ℤ) •
        Y (((A.field a)[[n + i]]) b) (-(m + r - i) - 1) x) =
      ∑ᶠ i : ℤ, (if 0 ≤ i then Ring.choose (m : ℂ) i.toNat else 0) •
        Y (((A.field a)[[n + i]]) b) (-(m + r - i) - 1) x := by
    apply finsum_nonneg_indices
    · intro i hi
      rw [if_neg (not_le.mpr hi), zero_smul]
    · intro i
      simp only [Int.natCast_nonneg, ite_true, Int.toNat_natCast]
      rw [← Ring.map_choose (Int.castRingHom ℂ) m i, Int.cast_smul_eq_zsmul]
  have hC :
      (∑ᶠ i : ℕ, ((-1 : ℤ) ^ i * Ring.choose n i) •
        (Y a (-(m + n - i) - 1) (Y b (-(r + i) - 1) x) -
         (n.negOnePow : ℤ) • Y b (-(n + r - i) - 1) (Y a (-(m + i) - 1) x))) =
      ∑ᶠ i : ℤ, ((i.negOnePow : ℂ) *
        (if 0 ≤ i then Ring.choose (n : ℂ) i.toNat else 0)) •
        (Y a (-(n + m - i) - 1) (Y b (-(r + i) - 1) x) -
         (n.negOnePow : ℂ) • Y b (-(n + r - i) - 1) (Y a (-(m + i) - 1) x)) := by
    apply finsum_nonneg_indices
    · intro i hi
      rw [if_neg (not_le.mpr hi), mul_zero, zero_smul]
    · intro i
      simp only [Int.natCast_nonneg, ite_true, Int.toNat_natCast]
      rw [Int.cast_smul_eq_zsmul, signed_choose_smul, add_comm n m]
  rw [hI, hC]
  exact eq_comm

/-- Regular complete exponent data on the existing native weak-module carrier. -/
def toNativeWeakModule (A : FormalVertexAxioms ℂ V) (Y : StateCoefficients ℂ V M)
    (hR : IsRegular Y) (hV : HasExponentVacuum A Y) (hJ : HasExponentJacobi A Y) :
    A.WeakModule M where
  field := toNativeFields Y hR
  field_vacuum := by
    apply VertexOperator.ext_ncoeff
    intro n
    rw [ncoeff_toNativeFields, hV, VertexOperator.ncoeff_idField]
    simp only [show (-n - 1 = 0) ↔ n = -1 by omega]
  jacobi a b x m n r := by
    have h := (moduleJacobi_normalization A Y a b x m n r).mp (hJ a b x n m r)
    simpa only [ncoeff_toNativeFields] using h

/-- Native weak-module fields recover the full exponent vacuum law. -/
theorem fromNativeFields_vacuum (A : FormalVertexAxioms ℂ V) (B : A.WeakModule M) :
    HasExponentVacuum A (fromNativeFields B.field) := by
  intro j
  change HVertexOperator.coeff (B.field A.vacuum) j = if j = 0 then 1 else 0
  rw [VertexOperator.coeff_eq_ncoeff, B.field_vacuum, VertexOperator.ncoeff_idField]
  simp only [show (-j - 1 = -1) ↔ j = 0 by omega]

/-- Native weak modules recover the full integer-indexed exponent Jacobi identity. -/
theorem fromNativeFields_jacobi (A : FormalVertexAxioms ℂ V) (B : A.WeakModule M) :
    HasExponentJacobi A (fromNativeFields B.field) := by
  intro a b x n m r
  apply (moduleJacobi_normalization A (fromNativeFields B.field) a b x m n r).mpr
  simpa only [fromNativeFields_mode] using B.jacobi a b x m n r

/-- The complete coefficient laws characterize the native weak-module structures exactly. -/
def exponentCoefficientsEquivWeakModule (A : FormalVertexAxioms ℂ V) :
    {Y : StateCoefficients ℂ V M //
      IsRegular Y ∧ HasExponentVacuum A Y ∧ HasExponentJacobi A Y} ≃ A.WeakModule M where
  toFun Y := toNativeWeakModule A Y.val Y.property.1 Y.property.2.1 Y.property.2.2
  invFun B := ⟨fromNativeFields B.field, fromNativeFields_regular B.field,
    fromNativeFields_vacuum A B, fromNativeFields_jacobi A B⟩
  left_inv Y := Subtype.ext (fromNativeFields_toNativeFields Y.val Y.property.1)
  right_inv B := by
    apply FormalVertexAxioms.WeakModule.ext
    exact toNativeFields_fromNativeFields B.field

section Morphisms

variable {N P : Type*} [AddCommGroup N] [Module ℂ N]
  [AddCommGroup P] [Module ℂ P]

/-- All exponent-intertwining linear maps are precisely the native module morphisms. -/
def exponentHomEquivNative (A : FormalVertexAxioms ℂ V)
    (B : A.WeakModule M) (C : A.WeakModule N) :
    {f : M →ₗ[ℂ] N // ∀ (a : V) (j : ℤ) (x : M),
      f (fromNativeFields B.field a j x) = fromNativeFields C.field a j (f x)} ≃
      FormalVertexAxioms.WeakModule.Hom B C where
  toFun f :=
    { toLinearMap := f.val
      map_ncoeff_field_apply' := by
        intro a n x
        simpa only [fromNativeFields_mode] using f.property a (-n - 1) x }
  invFun f := ⟨f.toLinearMap, by
    intro a j x
    have h := f.map_ncoeff_field_apply a (-j - 1) x
    simpa only [← fromNativeFields_mode, show -(-j - 1) - 1 = j by omega,
      FormalVertexAxioms.WeakModule.Hom.coe_toLinearMap] using h⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := by
    apply FormalVertexAxioms.WeakModule.Hom.toLinearMap_injective
    rfl

/-- Forward transport retains exactly the given linear map. -/
theorem exponentHomEquivNative_toLinearMap (A : FormalVertexAxioms ℂ V)
    (B : A.WeakModule M) (C : A.WeakModule N) (f) :
    ((exponentHomEquivNative A B C) f).toLinearMap = f.val := rfl

/-- The identity uses the existing native morphism, with the identity coefficient map. -/
theorem exponentHomEquivNative_symm_id (A : FormalVertexAxioms ℂ V)
    (B : A.WeakModule M) :
    ((exponentHomEquivNative A B B).symm
      (FormalVertexAxioms.WeakModule.Hom.id B)).val = LinearMap.id :=
  FormalVertexAxioms.WeakModule.Hom.toLinearMap_id B

/-- Native composition recovers composition of the original coefficient-intertwining maps. -/
theorem exponentHomEquivNative_symm_comp (A : FormalVertexAxioms ℂ V)
    {B : A.WeakModule M} {C : A.WeakModule N} {D : A.WeakModule P}
    (g : FormalVertexAxioms.WeakModule.Hom C D)
    (f : FormalVertexAxioms.WeakModule.Hom B C) :
    ((exponentHomEquivNative A B D).symm (g.comp f)).val =
      ((exponentHomEquivNative A C D).symm g).val.comp
        ((exponentHomEquivNative A B C).symm f).val :=
  FormalVertexAxioms.WeakModule.Hom.toLinearMap_comp g f

end Morphisms

end TauCeti.VertexCoefficientComparison
