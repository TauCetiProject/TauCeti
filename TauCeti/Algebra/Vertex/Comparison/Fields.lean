/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
Source work aided by Muse Spark and Codex.
-/
module

public import TauCeti.Algebra.Vertex.Comparison.Locality

/-! Adapted from the maintained Lean_VOA source and its exact field/weak-module
comparison proofs. We deeply thank Fedor K. Popov and Leonardo Rastelli for their
foundational work. Tau Ceti integration by Jin-Cheng Guu, aided by Muse Spark
and Codex. Original author and Apache-2.0 notices are retained. -/

/-!
# Exponent coefficients and native Laurent fields

The dictionary preserves every coefficient, pointwise truncation on each state
and action vector, and every locality order. It uses the existing native field
carrier and requires no conformal vector, grading or uniform truncation bound.

We deeply thank Fedor K. Popov and Leonardo Rastelli for their foundational
Lean VOA work and the maintained source that motivated this full transport.
-/

@[expose] public section

noncomputable section

namespace TauCeti.VertexCoefficientComparison

open scoped VertexOperator

section FieldDictionary

section Coefficients

variable {R V M : Type*} [CommSemiring R] [AddCommMonoid V] [AddCommGroup M]
  [Module R V] [Module R M]

/-- The unnormalized coefficient family of the maintained state-field map. -/
abbrev StateCoefficients (R V M : Type*) [CommSemiring R] [AddCommMonoid V]
    [AddCommGroup M] [Module R V] [Module R M] :=
  V →ₗ[R] (ℤ → Module.End R M)

/-- VA5, with mode n at coefficient −n−1 and a bound depending on both vectors. -/
def IsRegular (Y : StateCoefficients R V M) : Prop :=
  ∀ (a : V) (b : M), ∃ N : ℤ, ∀ n : ℤ, N ≤ n → (Y a (-n - 1)) b = 0

/-- Source mode truncation gives exactly the bounded-pole condition of `of_coeff`. -/
theorem support_bddBelow (Y : StateCoefficients R V M) (h : IsRegular Y) (a : V) (b : M) :
    BddBelow (Function.support fun j : ℤ => (Y a j) b) := by
  obtain ⟨N, hN⟩ := h a b
  refine ⟨-N, ?_⟩
  intro j hj
  change (Y a j) b ≠ 0 at hj
  by_contra hjN
  have hz := hN (-j - 1) (by omega)
  rw [show -(-j - 1) - 1 = j by omega] at hz
  exact hj hz

end Coefficients

variable {R V M : Type*} [CommRing R] [AddCommMonoid V] [AddCommGroup M]
  [Module R V] [Module R M]

/-- Convert the actual all-state family to native Laurent fields on the same action carrier M. -/
def toNativeFields (Y : StateCoefficients R V M) (h : IsRegular Y) :
    V →ₗ[R] VertexOperator R M where
  toFun a := VertexOperator.of_coeff (Y a) (support_bddBelow Y h a)
  map_add' a b := by
    apply VertexOperator.ext_ncoeff
    intro n
    change (VertexOperator.of_coeff (Y (a + b)) (support_bddBelow Y h (a + b)))[[n]] =
      (VertexOperator.of_coeff (Y a) (support_bddBelow Y h a))[[n]] +
        (VertexOperator.of_coeff (Y b) (support_bddBelow Y h b))[[n]]
    exact ((VertexOperator.ncoeff_of_coeff (Y (a + b))
      (support_bddBelow Y h (a + b)) n).trans
        (congrFun (Y.map_add a b) (-n - 1))).trans
      (congrArg₂ (fun x y : Module.End R M => x + y)
        (VertexOperator.ncoeff_of_coeff (Y a) (support_bddBelow Y h a) n).symm
        (VertexOperator.ncoeff_of_coeff (Y b) (support_bddBelow Y h b) n).symm)
  map_smul' c a := by
    apply VertexOperator.ext_ncoeff
    intro n
    change (VertexOperator.of_coeff (Y (c • a)) (support_bddBelow Y h (c • a)))[[n]] =
      c • (VertexOperator.of_coeff (Y a) (support_bddBelow Y h a))[[n]]
    exact ((VertexOperator.ncoeff_of_coeff (Y (c • a))
      (support_bddBelow Y h (c • a)) n).trans
        (congrFun (Y.map_smul c a) (-n - 1))).trans
      (congrArg (fun x : Module.End R M => c • x)
        (VertexOperator.ncoeff_of_coeff (Y a) (support_bddBelow Y h a) n).symm)

/-- Every integer mode is preserved on every state, as an actual endomorphism of M. -/
@[simp]
theorem ncoeff_toNativeFields (Y : StateCoefficients R V M) (h : IsRegular Y)
    (a : V) (n : ℤ) :
    (toNativeFields Y h a)[[n]] = Y a (-n - 1) := by
  exact VertexOperator.ncoeff_of_coeff (Y a) (support_bddBelow Y h a) n

/-- The exact source coefficient is recovered, not only a bounded set of modes. -/
@[simp]
theorem coeff_toNativeFields (Y : StateCoefficients R V M) (h : IsRegular Y)
    (a : V) (j : ℤ) :
    HVertexOperator.coeff (toNativeFields Y h a) j = Y a j := by
  rw [VertexOperator.coeff_eq_ncoeff, ncoeff_toNativeFields,
    show -(-j - 1) - 1 = j by omega]

/-- The conversion does not depend on the chosen proof of pointwise regularity. -/
theorem toNativeFields_proof_independent (Y : StateCoefficients R V M)
    (h₁ h₂ : IsRegular Y) : toNativeFields Y h₁ = toNativeFields Y h₂ := by
  apply LinearMap.ext
  intro a
  apply VertexOperator.ext_ncoeff
  intro n
  simp only [ncoeff_toNativeFields]

/-- Native fields determine the entire source state-field family. -/
theorem toNativeFields_injective {Y Z : StateCoefficients R V M}
    (hY : IsRegular Y) (hZ : IsRegular Z)
    (h : toNativeFields Y hY = toNativeFields Z hZ) : Y = Z := by
  apply LinearMap.ext
  intro a
  funext j
  have e := congrArg (fun F : V →ₗ[R] VertexOperator R M =>
    HVertexOperator.coeff (F a) j) h
  simpa only [coeff_toNativeFields] using e

/-- Recover the whole exponent-indexed state-field family from native fields. -/
def fromNativeFields (F : V →ₗ[R] VertexOperator R M) : StateCoefficients R V M where
  toFun a := fun j => HVertexOperator.coeff (F a) j
  map_add' a b := by
    funext j
    change HVertexOperator.coeff (F (a + b)) j =
      HVertexOperator.coeff (F a) j + HVertexOperator.coeff (F b) j
    simp only [map_add]
    rfl
  map_smul' c a := by
    funext j
    change HVertexOperator.coeff (F (c • a)) j = c • HVertexOperator.coeff (F a) j
    simp only [map_smul]
    rfl

/-- The reverse dictionary preserves every normalized mode. -/
@[simp]
theorem fromNativeFields_mode (F : V →ₗ[R] VertexOperator R M) (a : V) (n : ℤ) :
    fromNativeFields F a (-n - 1) = (F a)[[n]] := by
  rfl

/-- Native Laurent fields supply the same pointwise source regularity condition. -/
theorem fromNativeFields_regular (F : V →ₗ[R] VertexOperator R M) :
    IsRegular (fromNativeFields F) := by
  intro a b
  obtain ⟨N, hN⟩ := (F a).exists_forall_ncoeff_apply_eq_zero b
  refine ⟨N, ?_⟩
  intro n hn
  simpa only [fromNativeFields_mode] using hN n hn

/-- Source coefficients survive a forward-then-reverse conversion unchanged. -/
@[simp]
theorem fromNativeFields_toNativeFields (Y : StateCoefficients R V M) (h : IsRegular Y) :
    fromNativeFields (toNativeFields Y h) = Y := by
  apply LinearMap.ext
  intro a
  funext j
  change HVertexOperator.coeff (toNativeFields Y h a) j = Y a j
  exact coeff_toNativeFields Y h a j

/-- Native fields survive a reverse-then-forward conversion unchanged. -/
@[simp]
theorem toNativeFields_fromNativeFields (F : V →ₗ[R] VertexOperator R M) :
    toNativeFields (fromNativeFields F) (fromNativeFields_regular F) = F := by
  apply LinearMap.ext
  intro a
  apply VertexOperator.ext_ncoeff
  intro n
  rw [ncoeff_toNativeFields, fromNativeFields_mode]

/-- The exact carrier dictionary between pointwise regular coefficient families
and all-state native Laurent fields; no grading or global pole bound is added. -/
def regularCoefficientsEquivNativeFields :
    {Y : StateCoefficients R V M // IsRegular Y} ≃ (V →ₗ[R] VertexOperator R M) where
  toFun Y := toNativeFields Y.val Y.property
  invFun F := ⟨fromNativeFields F, fromNativeFields_regular F⟩
  left_inv Y := Subtype.ext (fromNativeFields_toNativeFields Y.val Y.property)
  right_inv F := toNativeFields_fromNativeFields F

end FieldDictionary

section StateLocality

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The actual source two-variable field commutator, indexed by exponents. -/
def stateCommutator (Y : StateCoefficients R V V) (a b : V) :
    FormalDistribution (Module.End R V) :=
  fun m n => Y a m * Y b n - Y b n * Y a m

/-- The constructed fields have the very same commutator as the source family. -/
theorem exponentCommutator_toNativeFields (Y : StateCoefficients R V V)
    (h : IsRegular Y) (a b : V) :
    exponentCommutator (toNativeFields Y h a) (toNativeFields Y h b) =
      stateCommutator Y a b := by
  funext m n
  simp only [exponentCommutator, stateCommutator, ncoeff_toNativeFields,
    show -(-m - 1) - 1 = m by omega, show -(-n - 1) - 1 = n by omega]

/-- Source locality of any order is equivalent to native locality of the same order. -/
theorem state_locality_iff (Y : StateCoefficients R V V) (h : IsRegular Y)
    (a b : V) (N : ℕ) :
    exponentMulSubPow N (stateCommutator Y a b) = 0 ↔
      (toNativeFields Y h a).IsLocalOfOrder (toNativeFields Y h b) N := by
  rw [← exponentCommutator_toNativeFields Y h a b, exponent_locality_iff]

/-- The entire all-state locality condition is preserved and reflected. -/
theorem all_state_locality_iff (Y : StateCoefficients R V V) (h : IsRegular Y) :
    (∀ (a : V) (b : V), ∃ N : ℕ, exponentMulSubPow N (stateCommutator Y a b) = 0) ↔
      ∀ (a : V) (b : V), ∃ N : ℕ,
        (toNativeFields Y h a).IsLocalOfOrder (toNativeFields Y h b) N := by
  constructor
  · intro hl a b
    obtain ⟨N, hN⟩ := hl a b
    exact ⟨N, (state_locality_iff Y h a b N).mp hN⟩
  · intro hl a b
    obtain ⟨N, hN⟩ := hl a b
    exact ⟨N, (state_locality_iff Y h a b N).mpr hN⟩

end StateLocality

end TauCeti.VertexCoefficientComparison
