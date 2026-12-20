/-
Copyright (c) 2026 jcguu95. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
-- Prepared by jcguu95@gmail.com, aided by Muse Spark and Codex.
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Quadratic.Contraction
public import TauCeti.Algebra.Lie.Heisenberg.Fock.Grading
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous.Derivation

/-!
# The Fock degree derivation and the first quadratic coefficient

Creation index j has weight j + 1. Extending this operator by the Leibniz rule
defines the intrinsic Fock degree derivation, independently of a form or a basis.
Polynomial coordinates identify it with the existing weighted polynomial
derivation. A finite identity contraction makes the first quadratic field
coefficient equal to this degree derivation on every state, so each existing
Fock weight piece has its stated eigenvalue.
-/

public section
noncomputable section
open scoped VertexOperator
open SymmetricAlgebra VertexOperator

namespace TauCeti.HeisenbergFockSpace
open TauCeti TauCeti.HeisenbergFockSpace TauCeti.HeisenbergFockSpace

variable {R H I : Type*} [CommRing R] [AddCommGroup H] [Module R H]

/-- The oscillator degree operator before extending by the Leibniz rule. -/
def creationDegree : Module.End R (ℕ →₀ H) :=
  Finsupp.lsum R fun j ↦ ((j : R) + 1) • Finsupp.lsingle j

/-- The native Fock Euler derivation for creation weight, independent of a basis or a form. -/
def degreeDerivation : Derivation R (HeisenbergFockSpace R H) (HeisenbergFockSpace R H) :=
  derivationOfEnd R (ℕ →₀ H) creationDegree

@[simp]
theorem degreeDerivation_ι_single (j : ℕ) (h : H) :
    degreeDerivation (ι R (ℕ →₀ H) (Finsupp.single j h)) =
      ((j : R) + 1) • ι R (ℕ →₀ H) (Finsupp.single j h) := by
  rw [degreeDerivation, derivationOfEnd_ι, creationDegree, Finsupp.lsum_single,
    LinearMap.smul_apply, Finsupp.lsingle_apply, map_smul]

/-- Polynomial coordinates identify the native degree derivation on every Fock state. -/
theorem equivMvPolynomial_degreeDerivation (b : Module.Basis I R H)
    (p : HeisenbergFockSpace R H) :
    SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ ↦ b) (degreeDerivation p) =
      (MvPolynomial.mkDerivation R fun i : Σ _ : ℕ, I ↦ (i.1 + 1) • MvPolynomial.X i)
        (SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ ↦ b) p) := by
  classical
  let c := Finsupp.basis fun _ : ℕ ↦ b
  let e := SymmetricAlgebra.equivMvPolynomial c
  have key : e.toLinearMap ∘ₗ degreeDerivation.toLinearMap ∘ₗ ι R (ℕ →₀ H) =
      ((MvPolynomial.mkDerivation R fun i : Σ _ : ℕ, I ↦
        (i.1 + 1) • MvPolynomial.X i)).toLinearMap ∘ₗ e.toLinearMap ∘ₗ ι R (ℕ →₀ H) := by
    apply c.ext
    rintro ⟨j, i⟩
    have hc : c ⟨j, i⟩ = Finsupp.single j (b i) := by simp [c, Finsupp.coe_basis]
    change e (degreeDerivation (ι R (ℕ →₀ H) (c ⟨j, i⟩))) =
      (MvPolynomial.mkDerivation R fun i : Σ _ : ℕ, I ↦
        (i.1 + 1) • MvPolynomial.X i) (e (ι R (ℕ →₀ H) (c ⟨j, i⟩)))
    rw [hc, degreeDerivation_ι_single, map_smul, ← hc]
    simp [e, ← Nat.cast_smul_eq_nsmul R]
  change e (degreeDerivation p) =
    (MvPolynomial.mkDerivation R fun i : Σ _ : ℕ, I ↦ (i.1 + 1) • MvPolynomial.X i) (e p)
  induction p using SymmetricAlgebra.induction with
  | algebraMap r => simp [e]
  | ι v => exact LinearMap.congr_fun key v
  | mul p q hp hq => simp [Derivation.leibniz, hp, hq]
  | add p q hp hq => simp [hp, hq]

/-- The native Euler operator acts by the actual weight on every existing Fock weight piece. -/
theorem degreeDerivation_of_mem_weightPiece (b : Module.Basis I R H) {d : ℕ}
    {p : HeisenbergFockSpace R H} (hp : p ∈ weightPiece b d) : degreeDerivation p = d • p := by
  apply (SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ ↦ b)).injective
  rw [equivMvPolynomial_degreeDerivation, map_nsmul]
  exact MvPolynomial.IsWeightedHomogeneous.derivation_eq_nsmul
    ((MvPolynomial.mkDerivation R fun i : Σ _ : ℕ, I ↦ (i.1 + 1) • MvPolynomial.X i))
    (fun i => MvPolynomial.mkDerivation_X R _ i) ((mem_weightPiece b).mp hp)

/-- The negative oscillator commutator fixes Euler's action on all creation generators. -/
theorem degreeDerivation_creation_commutator (B : LinearMap.BilinForm R H) (j : ℕ) (h : H) :
    (degreeDerivation (R := R) (H := H) : Module.End R (HeisenbergFockSpace R H)) *
        modeOperator B (Int.negSucc j) h -
      modeOperator B (Int.negSucc j) h *
        (degreeDerivation (R := R) (H := H) : Module.End R (HeisenbergFockSpace R H)) =
        (j + 1) • modeOperator B (Int.negSucc j) h := by
  apply LinearMap.ext
  intro p
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, modeOperator_negSucc,
    LinearMap.mulLeft_apply, Derivation.coeFn_coe, Derivation.leibniz,
    degreeDerivation_ι_single, LinearMap.smul_apply]
  simp [← Nat.cast_smul_eq_nsmul R, mul_comm]

/-- The first finite-contraction quadratic coefficient is the full Fock Euler operator. -/
theorem weighted_quadratic_degree [HasUniqueDiv (HeisenbergFockSpace R H)]
    {J : Type*} (B : LinearMap.BilinForm R H) (hB : B.IsSymm)
    (s : Finset J) (c : J → R) (a b : J → H)
    (hc : ∀ h : H, ∑ i ∈ s, c i • (B h (a i) • b i + B h (b i) • a i) = h) :
    ((formalVertexAxioms B hB).field
      (∑ i ∈ s, c i • (ι R (ℕ →₀ H) (Finsupp.single 0 (a i)) *
        ι R (ℕ →₀ H) (Finsupp.single 0 (b i)))))[[1]] =
      (degreeDerivation (R := R) (H := H) : Module.End R (HeisenbergFockSpace R H)) := by
  let A := formalVertexAxioms B hB
  let Q := ∑ i ∈ s, c i • (ι R (ℕ →₀ H) (Finsupp.single 0 (a i)) *
    ι R (ℕ →₀ H) (Finsupp.single 0 (b i)))
  let E : Module.End R (HeisenbergFockSpace R H) := degreeDerivation (R := R) (H := H)
  let D : Module.End R (HeisenbergFockSpace R H) := (A.field Q)[[1]] - E
  have hcomm (j : ℕ) (h : H) : D * modeOperator B (Int.negSucc j) h =
      modeOperator B (Int.negSucc j) h * D := by
    have hx := weighted_quadratic_mixed B hB s c a b hc h 1 (Int.negSucc j)
    simp only [ncoeff_bosonField, Ring.lie_def] at hx
    have ht := degreeDerivation_creation_commutator B j h
    have heq : (A.field Q)[[1]] * modeOperator B (Int.negSucc j) h -
        modeOperator B (Int.negSucc j) h * (A.field Q)[[1]] =
          E * modeOperator B (Int.negSucc j) h - modeOperator B (Int.negSucc j) h * E := by
      dsimp only [A, Q, E]
      rw [hx, ht]
      simp [Int.negSucc_eq, ← Int.cast_smul_eq_zsmul R,
        ← Nat.cast_smul_eq_nsmul R, sub_eq_add_neg, add_comm]
    apply sub_eq_zero.mp
    calc
      D * modeOperator B (Int.negSucc j) h - modeOperator B (Int.negSucc j) h * D =
        ((A.field Q)[[1]] * modeOperator B (Int.negSucc j) h -
          modeOperator B (Int.negSucc j) h * (A.field Q)[[1]]) -
        (E * modeOperator B (Int.negSucc j) h - modeOperator B (Int.negSucc j) h * E) := by
          dsimp only [D]
          rw [sub_mul, mul_sub]
          abel
      _ = 0 := by rw [heq, sub_self]
  have hE : E 1 = 0 := by
    dsimp only [E]
    rw [Derivation.coeFn_coe]
    exact degreeDerivation.map_one_eq_zero
  have h1 : (1 : HeisenbergFockSpace R H) ∈ D.ker := by
    apply LinearMap.mem_ker.mpr
    dsimp only [D]
    rw [LinearMap.sub_apply, hE, sub_zero]
    simpa only [A, formalVertexAxioms_vacuum] using
      A.ncoeff_field_apply_vacuum_of_nonneg Q 1 (by omega)
  have hstable (n : ℤ) (hn : n < 0) (h : H) (p : HeisenbergFockSpace R H)
      (hp : p ∈ D.ker) : modeOperator B n h p ∈ D.ker := by
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = Int.negSucc j := ⟨(-n - 1).toNat, by omega⟩
    apply LinearMap.mem_ker.mpr
    have heq := LinearMap.congr_fun (hcomm j h) p
    rw [mul_apply_eq_comp, mul_apply_eq_comp] at heq
    rw [heq, LinearMap.mem_ker.mp hp, map_zero]
  have hD := LinearMap.ker_eq_top.mp (eq_top_of_one_mem B D.ker h1 hstable)
  dsimp only [D] at hD
  exact sub_eq_zero.mp hD

/-- All creation-weight pieces carry their expected eigenvalue for the actual quadratic field. -/
theorem weighted_quadratic_weightPiece [HasUniqueDiv (HeisenbergFockSpace R H)]
    {J : Type*} (B : LinearMap.BilinForm R H) (hB : B.IsSymm)
    (s : Finset J) (c : J → R) (a b : J → H)
    (hc : ∀ h : H, ∑ i ∈ s, c i • (B h (a i) • b i + B h (b i) • a i) = h)
    (basis : Module.Basis I R H) {d : ℕ} {p : HeisenbergFockSpace R H}
    (hp : p ∈ weightPiece basis d) :
    (((formalVertexAxioms B hB).field
      (∑ i ∈ s, c i • (ι R (ℕ →₀ H) (Finsupp.single 0 (a i)) *
        ι R (ℕ →₀ H) (Finsupp.single 0 (b i)))))[[1]]) p = d • p := by
  rw [weighted_quadratic_degree B hB s c a b hc, Derivation.coeFn_coe]
  exact degreeDerivation_of_mem_weightPiece basis hp

end TauCeti.HeisenbergFockSpace

