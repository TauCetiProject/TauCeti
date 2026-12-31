/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Algebra.Vertex.Comparison.Fields
public import TauCeti.Algebra.Vertex.Module.Hom
public import TauCeti.Algebra.BigOperators.Finprod
public import Mathlib.Data.Nat.Cast.SetInterval

/-!
# Full exponent-indexed weak-module transport

Regular coefficient families satisfying the exponent-indexed vacuum and complete
Jacobi laws, collected as `ExponentWeakModule`, are equivalent to existing native weak
modules. All integer indices are retained. The comparison neither truncates the Jacobi
identity nor assumes finite support of each infinite sum. Morphisms keep their underlying
linear maps.

We deeply thank Fedor K. Popov and Leonardo Rastelli for the original Lean VOA
work and mathematical foundations. Their maintained source motivated this exact
normalization and the complete object and morphism comparison.

The vacuum, full Jacobi and all-mode morphism formulas are adapted from
`WeakModule.vacuum_YM`, `WeakModule.jacobi` and `WeakModule.Hom` in
[the maintained source](
https://github.com/jcguu95/Lean_VOA/blob/72b113f91d/VOA/Maintained/Modules/Modules/WeakModule.lean).
The abbreviated link identifies the pinned commit
`72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1`.
The native equivalences below are our comparison proofs. Integer binomial coefficients
are cast into the coefficient ring, agreeing with the complex source by `Ring.map_choose`.

Source work aided by Muse Spark and Codex.
-/

public section
noncomputable section

namespace TauCeti.VertexCoefficientComparison

open scoped VertexOperator BigOperators

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

section Vacuum

variable {M : Type*} [AddCommMonoid M] [Module R M]

/-- The exact exponent-indexed vacuum condition. -/
def HasExponentVacuum (A : FormalVertexAxioms R V) (Y : StateCoefficients R V M) : Prop :=
  ∀ j : ℤ, Y A.vacuum j = if j = 0 then 1 else 0

/-- Introduce or eliminate the exponent vacuum law without unfolding the predicate. -/
theorem hasExponentVacuum_iff (A : FormalVertexAxioms R V)
    (Y : StateCoefficients R V M) :
    HasExponentVacuum A Y ↔ ∀ j : ℤ, Y A.vacuum j = if j = 0 then 1 else 0 := by
  simp only [HasExponentVacuum]

end Vacuum

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- Regular exponent data preserve the vacuum exactly when their native field is the identity.
This criterion requires neither Jacobi nor a weak-module structure. -/
theorem hasExponentVacuum_iff_toNativeFields_vacuum (A : FormalVertexAxioms R V)
    (Y : StateCoefficients R V M) (hR : IsRegular Y) :
    HasExponentVacuum A Y ↔ toNativeFields Y hR A.vacuum = VertexOperator.idField := by
  constructor
  · intro hV
    apply VertexOperator.ext_ncoeff
    intro n
    rw [ncoeff_toNativeFields, (hasExponentVacuum_iff A Y).mp hV,
      VertexOperator.ncoeff_idField]
    simp only [sub_eq_zero, neg_eq_iff_eq_neg]
  · intro hF
    apply (hasExponentVacuum_iff A Y).mpr
    intro j
    rw [← coeff_toNativeFields Y hR, hF, VertexOperator.coeff_eq_ncoeff,
      VertexOperator.ncoeff_idField]
    simp only [sub_eq_iff_eq_add, neg_add_cancel, neg_eq_zero]

/-- The full exponent-indexed Jacobi identity, with every integer upper index. -/
def HasExponentJacobi (A : FormalVertexAxioms R V) (Y : StateCoefficients R V M) : Prop :=
  ∀ (a b : V) (x : M) (n m r : ℤ),
    (∑ᶠ i : ℤ, ((i.negOnePow : R) *
      (if 0 ≤ i then ((Ring.choose n i.toNat : ℤ) : R) else 0)) •
      (Y a (-(n + m - i) - 1) (Y b (-(r + i) - 1) x) -
       (n.negOnePow : R) • Y b (-(n + r - i) - 1) (Y a (-(m + i) - 1) x))) =
    ∑ᶠ i : ℤ, (if 0 ≤ i then ((Ring.choose m i.toNat : ℤ) : R) else 0) •
      Y (((A.field a)[[n + i]]) b) (-(m + r - i) - 1) x

/-- Introduce or eliminate the complete exponent Jacobi law without unfolding the predicate. -/
theorem hasExponentJacobi_iff (A : FormalVertexAxioms R V)
    (Y : StateCoefficients R V M) :
    HasExponentJacobi A Y ↔ ∀ (a b : V) (x : M) (n m r : ℤ),
    (∑ᶠ i : ℤ, ((i.negOnePow : R) *
      (if 0 ≤ i then ((Ring.choose n i.toNat : ℤ) : R) else 0)) •
      (Y a (-(n + m - i) - 1) (Y b (-(r + i) - 1) x) -
       (n.negOnePow : R) • Y b (-(n + r - i) - 1) (Y a (-(m + i) - 1) x))) =
    ∑ᶠ i : ℤ, (if 0 ≤ i then ((Ring.choose m i.toNat : ℤ) : R) else 0) •
      Y (((A.field a)[[n + i]]) b) (-(m + r - i) - 1) x := by
  simp only [HasExponentJacobi]

/-- Integer-indexed Jacobi with cast integer coefficients is equivalent to the natural-indexed
finite-sum formulation for arbitrary coefficient families. No sum is distributed. -/
theorem exponent_jacobi_iff_mode_jacobi (A : FormalVertexAxioms R V)
    (Y : StateCoefficients R V M) (a b : V) (x : M) (m n r : ℤ) :
    ((∑ᶠ i : ℤ, ((i.negOnePow : R) *
      (if 0 ≤ i then ((Ring.choose n i.toNat : ℤ) : R) else 0)) •
      (Y a (-(n + m - i) - 1) (Y b (-(r + i) - 1) x) -
       (n.negOnePow : R) • Y b (-(n + r - i) - 1) (Y a (-(m + i) - 1) x))) =
     ∑ᶠ i : ℤ, (if 0 ≤ i then ((Ring.choose m i.toNat : ℤ) : R) else 0) •
      Y (((A.field a)[[n + i]]) b) (-(m + r - i) - 1) x) ↔
    ((∑ᶠ i : ℕ, (Ring.choose m i : ℤ) •
      Y (((A.field a)[[n + i]]) b) (-(m + r - i) - 1) x) =
     ∑ᶠ i : ℕ, ((-1 : ℤ) ^ i * Ring.choose n i) •
      (Y a (-(m + n - i) - 1) (Y b (-(r + i) - 1) x) -
       (n.negOnePow : ℤ) • Y b (-(n + r - i) - 1) (Y a (-(m + i) - 1) x))) := by
  let F : ℤ → M := fun i => (if 0 ≤ i then ((Ring.choose m i.toNat : ℤ) : R) else 0) •
    Y (((A.field a)[[n + i]]) b) (-(m + r - i) - 1) x
  let G : ℤ → M := fun i => ((i.negOnePow : R) *
    (if 0 ≤ i then ((Ring.choose n i.toNat : ℤ) : R) else 0)) •
    (Y a (-(n + m - i) - 1) (Y b (-(r + i) - 1) x) -
     (n.negOnePow : R) • Y b (-(n + r - i) - 1) (Y a (-(m + i) - 1) x))
  have reindexSum (H : ℤ → M) (hH : ∀ i, ¬0 ≤ i → H i = 0) :
      (∑ᶠ i : ℕ, H i) = ∑ᶠ i : ℤ, H i :=
    TauCeti.finsum_comp_eq_of_injective (Nat.cast_injective (R := ℤ)) H (by
      intro i hi
      exact hH i (by simpa only [Nat.range_cast_int, Set.mem_Ici] using hi))
  have hI : (∑ᶠ i : ℕ, (Ring.choose m i : ℤ) •
      Y (((A.field a)[[n + i]]) b) (-(m + r - i) - 1) x) = ∑ᶠ i : ℤ, F i := by
    calc
      _ = ∑ᶠ i : ℕ, F i := by
        apply finsum_congr
        intro i
        simp only [F, Int.natCast_nonneg, ite_true, Int.toNat_natCast,
          Int.cast_smul_eq_zsmul]
      _ = ∑ᶠ i : ℤ, F i := reindexSum F (by
        intro i hi
        simp only [F, hi, ite_false, zero_smul])
  have hC : (∑ᶠ i : ℕ, ((-1 : ℤ) ^ i * Ring.choose n i) •
      (Y a (-(m + n - i) - 1) (Y b (-(r + i) - 1) x) -
       (n.negOnePow : ℤ) • Y b (-(n + r - i) - 1) (Y a (-(m + i) - 1) x))) =
      ∑ᶠ i : ℤ, G i := by
    calc
      _ = ∑ᶠ i : ℕ, G i := by
        apply finsum_congr
        intro i
        simp only [G, Int.natCast_nonneg, ite_true, Int.toNat_natCast,
          ← Int.cast_mul, Int.cast_smul_eq_zsmul, Int.coe_negOnePow_natCast]
        rw [add_comm n m]
      _ = ∑ᶠ i : ℤ, G i := reindexSum G (by
        intro i hi
        simp only [G, hi, ite_false, mul_zero, zero_smul])
  change (∑ᶠ i : ℤ, G i) = (∑ᶠ i : ℤ, F i) ↔ _
  rw [hI, hC]
  exact eq_comm

/-- Regular complete exponent data on the existing native weak-module carrier. -/
def toNativeWeakModule (A : FormalVertexAxioms R V) (Y : StateCoefficients R V M)
    (hR : IsRegular Y) (hV : HasExponentVacuum A Y) (hJ : HasExponentJacobi A Y) :
    A.WeakModule M where
  field := toNativeFields Y hR
  field_vacuum := (hasExponentVacuum_iff_toNativeFields_vacuum A Y hR).mp hV
  jacobi a b x m n r := by
    have h :=
      (exponent_jacobi_iff_mode_jacobi A Y a b x m n r).mp
        ((hasExponentJacobi_iff A Y).mp hJ a b x n m r)
    simpa only [ncoeff_toNativeFields] using h

/-- The transported weak module has exactly the constructed native field map. -/
@[simp]
theorem toNativeWeakModule_field (A : FormalVertexAxioms R V)
    (Y : StateCoefficients R V M) (hR : IsRegular Y)
    (hV : HasExponentVacuum A Y) (hJ : HasExponentJacobi A Y) :
    (toNativeWeakModule A Y hR hV hJ).field = toNativeFields Y hR := by
  simp only [toNativeWeakModule]

/-- Native weak-module fields recover the full exponent vacuum law. -/
theorem _root_.TauCeti.FormalVertexAxioms.WeakModule.toVertexExponentCoefficients_vacuum
    {A : FormalVertexAxioms R V} (B : A.WeakModule M) :
    HasExponentVacuum A (LinearMap.toVertexExponentCoefficients B.field) := by
  apply (hasExponentVacuum_iff_toNativeFields_vacuum A _
    B.field.toVertexExponentCoefficients_isRegular).mpr
  rw [LinearMap.toNativeFields_toVertexExponentCoefficients, B.field_vacuum]

/-- Native weak modules recover the full integer-indexed exponent Jacobi identity. -/
theorem _root_.TauCeti.FormalVertexAxioms.WeakModule.toVertexExponentCoefficients_jacobi
    {A : FormalVertexAxioms R V} (B : A.WeakModule M) :
    HasExponentJacobi A (LinearMap.toVertexExponentCoefficients B.field) := by
  apply (hasExponentJacobi_iff A _).mpr
  intro a b x n m r
  apply (exponent_jacobi_iff_mode_jacobi A
    (LinearMap.toVertexExponentCoefficients B.field) a b x m n r).mpr
  simpa only [LinearMap.toVertexExponentCoefficients_apply, VertexOperator.ncoeff_apply]
    using B.jacobi a b x m n r

/-- Complete exponent data for a weak module over a fixed formal vertex algebra: a regular
coefficient family satisfying the exponent vacuum and complete Jacobi laws. -/
abbrev ExponentWeakModule (A : FormalVertexAxioms R V) (M : Type*) [AddCommGroup M] [Module R M] :=
  {Y : StateCoefficients R V M // IsRegular Y ∧ HasExponentVacuum A Y ∧ HasExponentJacobi A Y}

/-- The complete coefficient laws characterize the native weak-module structures exactly. -/
def exponentCoefficientsEquivWeakModule (A : FormalVertexAxioms R V) :
    ExponentWeakModule A M ≃ A.WeakModule M where
  toFun Y := toNativeWeakModule A Y.val Y.property.1 Y.property.2.1 Y.property.2.2
  invFun B := ⟨LinearMap.toVertexExponentCoefficients B.field,
    LinearMap.toVertexExponentCoefficients_isRegular B.field,
    B.toVertexExponentCoefficients_vacuum,
    B.toVertexExponentCoefficients_jacobi⟩
  left_inv Y :=
    Subtype.ext (LinearMap.toVertexExponentCoefficients_toNativeFields Y.val Y.property.1)
  right_inv B := by
    apply FormalVertexAxioms.WeakModule.ext
    exact LinearMap.toNativeFields_toVertexExponentCoefficients B.field

/-- The forward weak-module equivalence has the original native field map. -/
@[simp]
theorem exponentCoefficientsEquivWeakModule_apply_field (A : FormalVertexAxioms R V)
    (Y : ExponentWeakModule A M) :
    (exponentCoefficientsEquivWeakModule A Y).field = toNativeFields Y.val Y.property.1 := by
  simp only [exponentCoefficientsEquivWeakModule, Equiv.coe_fn_mk, toNativeWeakModule_field]

/-- The inverse weak-module equivalence retains every exponent coefficient. -/
@[simp]
theorem exponentCoefficientsEquivWeakModule_symm_apply_val (A : FormalVertexAxioms R V)
    (B : A.WeakModule M) :
    ((exponentCoefficientsEquivWeakModule A).symm B).val =
      B.field.toVertexExponentCoefficients := by
  simp only [exponentCoefficientsEquivWeakModule, Equiv.symm_mk, Equiv.coe_fn_mk]

section Morphisms

variable {N : Type*} [AddCommGroup N] [Module R N]

/-- All exponent-intertwining linear maps are precisely the native module morphisms. -/
def exponentHomEquivNative (A : FormalVertexAxioms R V)
    (B : A.WeakModule M) (C : A.WeakModule N) :
    {f : M →ₗ[R] N // ∀ (a : V) (j : ℤ) (x : M),
      f (LinearMap.toVertexExponentCoefficients B.field a j x) =
        LinearMap.toVertexExponentCoefficients C.field a j (f x)} ≃
      FormalVertexAxioms.WeakModule.Hom B C where
  toFun f :=
    { toLinearMap := f.val
      map_ncoeff_field_apply' := by
        intro a n x
        simpa only [LinearMap.toVertexExponentCoefficients_apply, VertexOperator.ncoeff_apply,
          LinearMap.toFun_eq_coe] using f.property a (-n - 1) x }
  invFun f := ⟨f.toLinearMap, by
    intro a j x
    simpa only [LinearMap.toVertexExponentCoefficients_apply, VertexOperator.coeff_eq_ncoeff,
      FormalVertexAxioms.WeakModule.Hom.coe_toLinearMap]
      using f.map_ncoeff_field_apply a (-j - 1) x⟩
  left_inv _ := Subtype.ext rfl
  right_inv f := by
    apply FormalVertexAxioms.WeakModule.Hom.toLinearMap_injective
    rfl

/-- The Hom dictionary preserves the underlying linear map in the forward direction. -/
@[simp]
theorem exponentHomEquivNative_apply_toLinearMap (A : FormalVertexAxioms R V)
    (B : A.WeakModule M) (C : A.WeakModule N)
    (f : {f : M →ₗ[R] N // ∀ (a : V) (j : ℤ) (x : M),
      f (B.field.toVertexExponentCoefficients a j x) =
        C.field.toVertexExponentCoefficients a j (f x)}) :
    (exponentHomEquivNative A B C f).toLinearMap = f.val := by
  simp only [exponentHomEquivNative, Equiv.coe_fn_mk]

/-- The inverse Hom dictionary preserves the underlying linear map. -/
@[simp]
theorem exponentHomEquivNative_symm_apply_val (A : FormalVertexAxioms R V)
    (B : A.WeakModule M) (C : A.WeakModule N)
    (f : FormalVertexAxioms.WeakModule.Hom B C) :
    ((exponentHomEquivNative A B C).symm f).val = f.toLinearMap := by
  simp only [exponentHomEquivNative, Equiv.symm_mk, Equiv.coe_fn_mk]

end Morphisms

end TauCeti.VertexCoefficientComparison
