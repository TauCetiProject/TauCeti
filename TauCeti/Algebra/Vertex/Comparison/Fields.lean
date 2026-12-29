/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Algebra.Vertex.VertexOperator

/-! The regularity convention is adapted from `PreVertexAlgebra.regularity` in
[the maintained Lean_VOA source](https://github.com/jcguu95/Lean_VOA/blob/72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1/VOA/Maintained/Foundations/Core/VertexAlgebra.lean).
The coefficient dictionary below is our comparison with the existing native field carrier.
We deeply thank Fedor K. Popov and Leonardo Rastelli for their foundational work.
Tau Ceti integration by Jin-Cheng Guu, aided by Muse Spark and Codex.
Original author and Apache-2.0 notices are retained. -/

/-!
# Exponent coefficients and native Laurent fields

The dictionary preserves every coefficient, pointwise truncation on each state
and action vector, and every locality order. It uses the existing native field
carrier and requires no conformal vector, grading or uniform truncation bound.

We deeply thank Fedor K. Popov and Leonardo Rastelli for their foundational
Lean VOA work and the maintained source that motivated this full transport.
-/

public section

noncomputable section

namespace TauCeti.VertexCoefficientComparison

open scoped VertexOperator

section FieldDictionary

section Coefficients

variable {R V M : Type*} [CommSemiring R] [AddCommMonoid V] [AddCommMonoid M]
  [Module R V] [Module R M]

/-- The unnormalized coefficient family of the maintained state-field map. -/
abbrev StateCoefficients (R V M : Type*) [CommSemiring R] [AddCommMonoid V]
    [AddCommMonoid M] [Module R V] [Module R M] :=
  V →ₗ[R] (ℤ → Module.End R M)

/-- For each state and action vector, sufficiently large modes annihilate that vector.
Mode n is read at exponent −n−1; the bound may depend on both vectors. -/
def IsRegular (Y : StateCoefficients R V M) : Prop :=
  ∀ (a : V) (b : M), ∃ N : ℤ, ∀ n : ℤ, N ≤ n → (Y a (-n - 1)) b = 0

/-- Regularity is exactly eventual mode vanishing for each state and action vector. -/
theorem isRegular_iff (Y : StateCoefficients R V M) :
    IsRegular Y ↔ ∀ (a : V) (b : M), ∃ N : ℤ,
      ∀ n : ℤ, N ≤ n → (Y a (-n - 1)) b = 0 := Iff.rfl

/-- Source mode truncation gives exactly the bounded-pole condition of `of_coeff`. -/
theorem support_bddBelow (Y : StateCoefficients R V M) (h : IsRegular Y) (a : V) (b : M) :
    BddBelow (Function.support fun j : ℤ => (Y a j) b) := by
  obtain ⟨N, hN⟩ := h a b
  exact Function.bddBelow_support_of_eventually_mode_eq_zero (fun j : ℤ => (Y a j) b) hN

/-- Eventual mode truncation is exactly bounded-below support on each action vector. -/
theorem isRegular_iff_bddBelow_support (Y : StateCoefficients R V M) :
    IsRegular Y ↔ ∀ (a : V) (b : M),
      BddBelow (Function.support fun j : ℤ => (Y a j) b) := by
  constructor
  · exact fun h a b => support_bddBelow Y h a b
  · intro h a b
    obtain ⟨L, hL⟩ := h a b
    refine ⟨-L + 1, ?_⟩
    intro n hn
    by_contra hz
    have hbound := hL (Function.mem_support.mpr hz)
    omega

end Coefficients

variable {R V M : Type*} [CommRing R] [AddCommMonoid V] [AddCommGroup M]
  [Module R V] [Module R M]

/-- Convert the actual all-state family to native Laurent fields on the same action carrier M. -/
def toNativeFields (Y : StateCoefficients R V M) (h : IsRegular Y) :
    V →ₗ[R] VertexOperator R M where
  toFun a := VertexOperator.of_coeff (Y a) (support_bddBelow Y h a)
  map_add' a b := by
    apply HVertexOperator.coeff_inj
    simp only [VertexOperator.of_coeff, HVertexOperator.coeff_of_coeff, map_add]
  map_smul' c a := by
    apply HVertexOperator.coeff_inj
    simp only [VertexOperator.of_coeff, HVertexOperator.coeff_of_coeff, map_smul, RingHom.id_apply]

/-- Every integer mode is preserved on every state, as an actual endomorphism of M. -/
@[simp]
theorem ncoeff_toNativeFields (Y : StateCoefficients R V M) (h : IsRegular Y)
    (a : V) (n : ℤ) :
    (toNativeFields Y h a)[[n]] = Y a (-n - 1) := by
  exact VertexOperator.ncoeff_of_coeff (Y a) (support_bddBelow Y h a) n

/-- Every exponent coefficient of the constructed native field is the original coefficient. -/
theorem coeff_toNativeFields (Y : StateCoefficients R V M) (h : IsRegular Y)
    (a : V) (j : ℤ) : HVertexOperator.coeff (toNativeFields Y h a) j = Y a j := by
  exact congrFun (HVertexOperator.coeff_of_coeff (Y a) _) j

/-- Recover the whole exponent-indexed state-field family from native fields. -/
def _root_.LinearMap.toVertexExponentCoefficients
    (F : V →ₗ[R] VertexOperator R M) : StateCoefficients R V M :=
  HVertexOperator.coeff.comp F

/-- Evaluate the full exponent coefficient family recovered from a native field map. -/
@[simp]
theorem _root_.LinearMap.toVertexExponentCoefficients_apply
    (F : V →ₗ[R] VertexOperator R M) (a : V) (j : ℤ) :
    F.toVertexExponentCoefficients a j = HVertexOperator.coeff (F a) j := by
  simp only [LinearMap.toVertexExponentCoefficients, LinearMap.comp_apply]

/-- Native Laurent fields supply the same pointwise source regularity condition. -/
theorem _root_.LinearMap.toVertexExponentCoefficients_isRegular (F : V →ₗ[R] VertexOperator R M) :
    IsRegular (LinearMap.toVertexExponentCoefficients F) := by
  intro a b
  obtain ⟨N, hN⟩ := (F a).exists_forall_ncoeff_apply_eq_zero b
  refine ⟨N, ?_⟩
  intro n hn
  simpa only [LinearMap.toVertexExponentCoefficients_apply, VertexOperator.ncoeff_apply]
    using hN n hn

/-- Source coefficients survive a forward-then-reverse conversion unchanged. -/
@[simp]
theorem _root_.LinearMap.toVertexExponentCoefficients_toNativeFields
    (Y : StateCoefficients R V M) (h : IsRegular Y) :
    LinearMap.toVertexExponentCoefficients (toNativeFields Y h) = Y := by
  exact LinearMap.ext fun a => HVertexOperator.coeff_of_coeff (Y a) _

/-- Native fields survive a reverse-then-forward conversion unchanged. -/
@[simp]
theorem _root_.LinearMap.toNativeFields_toVertexExponentCoefficients
    (F : V →ₗ[R] VertexOperator R M) :
    toNativeFields (LinearMap.toVertexExponentCoefficients F)
      (LinearMap.toVertexExponentCoefficients_isRegular F) = F := by
  exact LinearMap.ext fun a => HVertexOperator.of_coeff_coeff (F a)

/-- Native fields determine the entire source state-field family. -/
theorem toNativeFields_injective {Y Z : StateCoefficients R V M}
    (hY : IsRegular Y) (hZ : IsRegular Z)
    (h : toNativeFields Y hY = toNativeFields Z hZ) : Y = Z := by
  have h' := congrArg LinearMap.toVertexExponentCoefficients h
  simpa only [LinearMap.toVertexExponentCoefficients_toNativeFields] using h'

/-- The exact carrier dictionary between pointwise regular coefficient families
and all-state native Laurent fields; no grading or global pole bound is added. -/
def regularCoefficientsEquivNativeFields :
    {Y : StateCoefficients R V M // IsRegular Y} ≃ (V →ₗ[R] VertexOperator R M) where
  toFun Y := toNativeFields Y.val Y.property
  invFun F := ⟨LinearMap.toVertexExponentCoefficients F,
    LinearMap.toVertexExponentCoefficients_isRegular F⟩
  left_inv Y := Subtype.ext (LinearMap.toVertexExponentCoefficients_toNativeFields Y.val Y.property)
  right_inv F := LinearMap.toNativeFields_toVertexExponentCoefficients F

/-- The forward equivalence projection is the native field conversion. -/
@[simp]
theorem regularCoefficientsEquivNativeFields_apply
    (Y : {Y : StateCoefficients R V M // IsRegular Y}) :
    regularCoefficientsEquivNativeFields Y = toNativeFields Y.val Y.property := by
  simp only [regularCoefficientsEquivNativeFields, Equiv.coe_fn_mk]

/-- The inverse equivalence projection recovers every exponent coefficient. -/
@[simp]
theorem _root_.LinearMap.regularCoefficientsEquivNativeFields_symm_apply_val
    (F : V →ₗ[R] VertexOperator R M) :
    (regularCoefficientsEquivNativeFields.symm F).val =
      F.toVertexExponentCoefficients := by
  simp only [regularCoefficientsEquivNativeFields, Equiv.coe_fn_mk, Equiv.symm_mk]

end FieldDictionary

end TauCeti.VertexCoefficientComparison


namespace LinearMap

open scoped VertexOperator
open TauCeti

variable {R V M : Type*} [CommRing R] [AddCommMonoid V] [AddCommGroup M]
  [Module R V] [Module R M]

/-- The coefficient at exponent `k` in the field of a finite state Laurent polynomial,
with the field variable replaced by its inverse exactly once. -/
def inverseFieldCoefficient (F : V →ₗ[R] VertexOperator R M) (k : ℤ) :
    (ℤ →₀ V) →ₗ[R] Module.End R M :=
  Finsupp.lsum R fun e ↦
    (LinearMap.proj (e - k) : (ℤ → Module.End R M) →ₗ[R] Module.End R M).comp
      (HVertexOperator.coeff.comp F)

/-- A state at exponent `e` contributes the native field mode `k - e - 1`. -/
@[simp]
theorem inverseFieldCoefficient_single (F : V →ₗ[R] VertexOperator R M)
    (k e : ℤ) (v : V) :
    inverseFieldCoefficient F k (Finsupp.single e v) = (F v)[[k - e - 1]] := by
  simp only [inverseFieldCoefficient, Finsupp.lsum_single, LinearMap.comp_apply, LinearMap.proj_apply]
  rw [VertexOperator.coeff_eq_ncoeff,
    show -(e - k) - 1 = k - e - 1 by ring]

end LinearMap
