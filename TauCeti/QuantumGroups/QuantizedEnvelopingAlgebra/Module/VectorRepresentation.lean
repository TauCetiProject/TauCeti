/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.WeightMatrix
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The vector representations of types `A₂` and `B₂`

This file defines the vector representations of `U = QuantizedEnvelopingAlgebra D q` for a Cartan
datum of type `A₂` (of dimension three) and of type `B₂` (of dimension five), as algebra maps to
matrices. It computes the root vectors `Tᵢ(Eⱼ)` of Lusztig's braid operators in them. These values
depend on every convention in the definition of `Tᵢ`: the order of the factors, the sign of the
exponents of `qᵢ`, and the use of `aᵢⱼ` and not `aⱼᵢ`.

The simple roots are indexed by `Fin 2`. The weight lattice `X` can be any lattice that contains the
highest weight `ω`.

* In type `A₂`, `⟨ω, h₀⟩ = 1` and `⟨ω, h₁⟩ = 0`. The weights are `ω`, `ω - α₀`, `ω - α₀ - α₁`, and
  `E₀ = e₀₁`, `E₁ = e₁₂`, `F₀ = e₁₀`, `F₁ = e₂₁`.
* In type `B₂`, `a₀₁ = -2` and `a₁₀ = -1`, so `α₀` is the short root, and `⟨ω, h₀⟩ = 0`,
  `⟨ω, h₁⟩ = 1`. The weights are `ω`, `ω - α₁`, `ω - α₀ - α₁`, `ω - 2α₀ - α₁`, `ω - 2α₀ - 2α₁`, and
  `E₀ = [2] e₁₂ + e₂₃`, `F₀ = e₂₁ + [2] e₃₂` with `[2]` at `q₀`, `E₁ = e₀₁ + e₃₄`,
  `F₁ = e₁₀ + e₄₃`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.vectorRepA2`: the vector representation of type `A₂`.
* `TauCeti.QuantizedEnvelopingAlgebra.vectorRepB2`: the vector representation of type `B₂`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.vectorRepA2_braidOperator_zero_e_one`: in type `A₂`, the root
  vector `T₀(E₁) = E₀E₁ - q₀⁻¹E₁E₀` acts as `e₀₂`.
* `TauCeti.QuantizedEnvelopingAlgebra.vectorRepB2_braidOperator_zero_e_one`: in type `B₂`, the root
  vector `T₀(E₁)` acts as `q₀⁻² e₀₃ + e₁₄`.

## References

* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, AMS, 1996,
  Chapter 5A.
* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 37.
-/

public section

noncomputable section

namespace TauCeti.QuantizedEnvelopingAlgebra

open Finset

variable {X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K]
  {D : CartanDatum (Fin 2) X Y} {q : K} {ω : X}

/-! ### Type `A₂` -/

section A2

/-- The weight matrices of the vector representation of type `A₂`. -/
private theorem isWeightMatrixTuple_A2 (h01 : D.cartan 0 1 = -1) (h10 : D.cartan 1 0 = -1)
    (hω₀ : D.pairing ω (D.coroot 0) = 1) (hω₁ : D.pairing ω (D.coroot 1) = 0)
    (hd : ∀ i, q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹ ≠ 0) :
    IsWeightMatrixTuple D q ![ω, ω - D.root 0, ω - D.root 0 - D.root 1]
      ![!![0, 1, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 0, 0, 1; 0, 0, 0]]
      ![!![0, 0, 0; 1, 0, 0; 0, 0, 0], !![0, 0, 0; 0, 0, 0; 0, 1, 0]] where
  e_mem i := Matrix.mem_weightSubmodule_iff_eq_add.mpr fun a b h => by
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp at h ⊢
  f_mem i := Matrix.mem_weightSubmodule_iff_eq_add.mpr fun a b h => by
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp at h ⊢ <;> abel
  commutator_self i := by
    ext a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp [hω₀, hω₁, h01, h10, hd]
  commute_e_f i j hij := by
    rw [commute_iff_eq]
    ext a b
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp at hij ⊢
  commute_e_e i j h := by fin_cases i <;> fin_cases j <;> simp [h01, h10] at h
  commute_f_f i j h := by fin_cases i <;> fin_cases j <;> simp [h01, h10] at h
  ne_add i j hij _ a b h := by
    have h₀ := congrArg (fun x => D.pairing x (D.coroot 0)) h
    have h₁ := congrArg (fun x => D.pairing x (D.coroot 1)) h
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp [D.serreLength_def, hω₀, hω₁, h01, h10] at hij h₀ h₁

variable (h01 : D.cartan 0 1 = -1) (h10 : D.cartan 1 0 = -1)
  (hω₀ : D.pairing ω (D.coroot 0) = 1) (hω₁ : D.pairing ω (D.coroot 1) = 0)
  (hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i))

/-- **The vector representation of type `A₂`.** Let `D` be a Cartan datum with `a₀₁ = a₁₀ = -1`, let
`ω` be a weight with `⟨ω, h₀⟩ = 1` and `⟨ω, h₁⟩ = 0`, and let `q₀` and `q₁` be nonzero and not roots
of unity. This is the representation of `U` on a space with basis vectors of weights `ω`, `ω - α₀`,
`ω - α₀ - α₁` in which `E₀`, `E₁`, `F₀`, `F₁` act by the matrix units `e₀₁`, `e₁₂`, `e₁₀`,
`e₂₁`. -/
def vectorRepA2 : QuantizedEnvelopingAlgebra D q →ₐ[K] Matrix (Fin 3) (Fin 3) K :=
  (isWeightMatrixTuple_A2 h01 h10 hω₀ hω₁ fun i => (hgen i).sub_inv_ne_zero).rep
    (ne_zero_pow (D.symmetrizer_pos 0).ne' (hgen 0).ne_zero) hgen

@[simp] theorem vectorRepA2_e (i : Fin 2) :
    vectorRepA2 h01 h10 hω₀ hω₁ hgen (e D q i) =
      ![!![0, 1, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 0, 0, 1; 0, 0, 0]] i :=
  IsWeightMatrixTuple.rep_e _ _ _ i

@[simp] theorem vectorRepA2_f (i : Fin 2) :
    vectorRepA2 h01 h10 hω₀ hω₁ hgen (f D q i) =
      ![!![0, 0, 0; 1, 0, 0; 0, 0, 0], !![0, 0, 0; 0, 0, 0; 0, 1, 0]] i :=
  IsWeightMatrixTuple.rep_f _ _ _ i

@[simp] theorem vectorRepA2_k (y : Y) :
    vectorRepA2 h01 h10 hω₀ hω₁ hgen (k D q y) =
      Matrix.diagonal fun a => q ^ D.pairing
        (![ω, ω - D.root 0, ω - D.root 0 - D.root 1] a) y :=
  IsWeightMatrixTuple.rep_k _ _ _ y

/-- The root vector `T₀(E₁) = E₀E₁ - q₀⁻¹E₁E₀` of type `A₂` acts on the vector representation as the
matrix unit `e₀₂`. -/
@[simp]
theorem vectorRepA2_braidOperator_zero_e_one :
    vectorRepA2 h01 h10 hω₀ hω₁ hgen (braidOperator hgen 0 (e D q 1)) =
      !![0, 0, 1; 0, 0, 0; 0, 0, 0] := by
  rw [braidOperator_e, braidImage_e_of_cartan_eq_neg_one h01 (hgen 0).sub_inv_ne_zero]
  ext a b
  fin_cases a <;> fin_cases b <;> simp

/-- The root vector `T₁(E₀) = E₁E₀ - q₁⁻¹E₀E₁` of type `A₂` acts on the vector representation as
`-q₁⁻¹ e₀₂`. -/
@[simp]
theorem vectorRepA2_braidOperator_one_e_zero :
    vectorRepA2 h01 h10 hω₀ hω₁ hgen (braidOperator hgen 1 (e D q 0)) =
      !![0, 0, -(q ^ D.symmetrizer 1)⁻¹; 0, 0, 0; 0, 0, 0] := by
  rw [braidOperator_e, braidImage_e_of_cartan_eq_neg_one h10 (hgen 1).sub_inv_ne_zero]
  ext a b
  fin_cases a <;> fin_cases b <;> simp

end A2

/-! ### Type `B₂` -/

section B2

variable (D ω) in
/-- The weights of the vector representation of type `B₂`. -/
private def weightB2 : Fin 5 → X :=
  ![ω, ω - D.root 1, ω - D.root 0 - D.root 1, ω - 2 • D.root 0 - D.root 1,
        ω - 2 • D.root 0 - 2 • D.root 1]

variable (D q) in
/-- The matrices of `E₀` and `E₁` in the vector representation of type `B₂`. -/
private def eB2 : Fin 2 → Matrix (Fin 5) (Fin 5) K :=
  ![!![0, 0, 0, 0, 0; 0, 0, quantumInteger (q ^ D.symmetrizer 0) 2, 0, 0; 0, 0, 0, 1, 0;
      0, 0, 0, 0, 0; 0, 0, 0, 0, 0],
    !![0, 1, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1; 0, 0, 0, 0, 0]]

variable (D q) in
/-- The matrices of `F₀` and `F₁` in the vector representation of type `B₂`. -/
private def fB2 : Fin 2 → Matrix (Fin 5) (Fin 5) K :=
  ![!![0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 1, 0, 0, 0;
      0, 0, quantumInteger (q ^ D.symmetrizer 0) 2, 0, 0; 0, 0, 0, 0, 0],
    !![0, 0, 0, 0, 0; 1, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 1, 0]]

/-- The mixed relations with one index in the vector representation of type `B₂`. -/
private theorem commutator_self_B2 (h01 : D.cartan 0 1 = -2) (h10 : D.cartan 1 0 = -1)
    (hω₀ : D.pairing ω (D.coroot 0) = 0) (hω₁ : D.pairing ω (D.coroot 1) = 1)
    (hd : ∀ i, q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹ ≠ 0) (i : Fin 2) :
    eB2 D q i * fB2 D q i - fB2 D q i * eB2 D q i = Matrix.diagonal fun a =>
      quantumInteger (q ^ D.symmetrizer i) (D.pairing (weightB2 D ω a) (D.coroot i)) := by
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [eB2, fB2, weightB2, hω₀, hω₁, h01, h10, hd]

/-- The mixed relations with two indices in the vector representation of type `B₂`. -/
private theorem commute_e_f_B2 (i j : Fin 2) (hij : i ≠ j) : Commute (eB2 D q i) (fB2 D q j) := by
  rw [commute_iff_eq]
  ext a b
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [eB2, fB2] at hij ⊢

/-- No two weights of the vector representation of type `B₂` differ by the weight of a quantum Serre
combination. -/
private theorem weightB2_ne_add (h01 : D.cartan 0 1 = -2) (h10 : D.cartan 1 0 = -1) (i j : Fin 2)
    (hij : i ≠ j) (a b : Fin 5) :
    weightB2 D ω a ≠ weightB2 D ω b + (D.serreLength i j • D.root i + D.root j) := by
  have hw (a) : weightB2 D ω a = ω + weightB2 D 0 a := by
    fin_cases a <;> simp [weightB2, sub_eq_add_neg, add_assoc]
  have hw₀ (a) : D.pairing (weightB2 D 0 a) (D.coroot 0) = ![0, 2, 0, -2, 0] a := by
    fin_cases a <;> simp [weightB2, h01]
  have hw₁ (a) : D.pairing (weightB2 D 0 a) (D.coroot 1) = ![0, -2, -1, 0, -2] a := by
    fin_cases a <;> simp [weightB2, h10]
  rw [hw a, hw b, add_assoc, Ne, add_right_inj]
  intro h
  have h₀ := congrArg (fun x => D.pairing x (D.coroot 0)) h
  have h₁ := congrArg (fun x => D.pairing x (D.coroot 1)) h
  simp only [map_add, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply, hw₀, hw₁,
    D.pairing_root_coroot, D.serreLength_def] at h₀ h₁
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by omega
  all_goals
    simp only [h01, h10, D.cartan_apply_self] at h₀ h₁
    clear h
    revert h₀ h₁ a b
    decide

/-- The weight matrices of the vector representation of type `B₂`. -/
private theorem isWeightMatrixTuple_B2 (h01 : D.cartan 0 1 = -2) (h10 : D.cartan 1 0 = -1)
    (hω₀ : D.pairing ω (D.coroot 0) = 0) (hω₁ : D.pairing ω (D.coroot 1) = 1)
    (hd : ∀ i, q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹ ≠ 0) :
    IsWeightMatrixTuple D q (weightB2 D ω) (eB2 D q) (fB2 D q) where
  e_mem i := Matrix.mem_weightSubmodule_iff_eq_add.mpr fun a b h => by
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [eB2, weightB2] at h ⊢ <;> abel
  f_mem i := Matrix.mem_weightSubmodule_iff_eq_add.mpr fun a b h => by
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [fB2, weightB2] at h ⊢ <;> abel
  commutator_self := commutator_self_B2 h01 h10 hω₀ hω₁ hd
  commute_e_f := commute_e_f_B2
  commute_e_e i j h := by fin_cases i <;> fin_cases j <;> simp [h01, h10] at h
  commute_f_f i j h := by fin_cases i <;> fin_cases j <;> simp [h01, h10] at h
  ne_add i j hij _ := weightB2_ne_add h01 h10 i j hij

variable (h01 : D.cartan 0 1 = -2) (h10 : D.cartan 1 0 = -1)
  (hω₀ : D.pairing ω (D.coroot 0) = 0) (hω₁ : D.pairing ω (D.coroot 1) = 1)
  (hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i))

/-- **The vector representation of type `B₂`.** Let `D` be a Cartan datum with `a₀₁ = -2` and
`a₁₀ = -1`, let `ω` be a weight with `⟨ω, h₀⟩ = 0` and `⟨ω, h₁⟩ = 1`, and let `q₀` and `q₁` be
nonzero and not roots of unity. This is the representation of `U` on a space with basis vectors of
weights `ω`, `ω - α₁`, `ω - α₀ - α₁`, `ω - 2α₀ - α₁`, `ω - 2α₀ - 2α₁` in which `E₀`, `E₁`, `F₀`,
`F₁` act by `[2] e₁₂ + e₂₃`, `e₀₁ + e₃₄`, `e₂₁ + [2] e₃₂`, `e₁₀ + e₄₃`, with `[2]` at `q₀`. -/
def vectorRepB2 : QuantizedEnvelopingAlgebra D q →ₐ[K] Matrix (Fin 5) (Fin 5) K :=
  (isWeightMatrixTuple_B2 h01 h10 hω₀ hω₁ fun i => (hgen i).sub_inv_ne_zero).rep
    (ne_zero_pow (D.symmetrizer_pos 0).ne' (hgen 0).ne_zero) hgen

@[simp] theorem vectorRepB2_e (i : Fin 2) :
    vectorRepB2 h01 h10 hω₀ hω₁ hgen (e D q i) =
      ![!![0, 0, 0, 0, 0; 0, 0, quantumInteger (q ^ D.symmetrizer 0) 2, 0, 0; 0, 0, 0, 1, 0;
          0, 0, 0, 0, 0; 0, 0, 0, 0, 0],
        !![0, 1, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1; 0, 0, 0, 0, 0]] i :=
  IsWeightMatrixTuple.rep_e _ _ _ i

@[simp] theorem vectorRepB2_f (i : Fin 2) :
    vectorRepB2 h01 h10 hω₀ hω₁ hgen (f D q i) =
      ![!![0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 1, 0, 0, 0;
          0, 0, quantumInteger (q ^ D.symmetrizer 0) 2, 0, 0; 0, 0, 0, 0, 0],
        !![0, 0, 0, 0, 0; 1, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 1, 0]] i :=
  IsWeightMatrixTuple.rep_f _ _ _ i

@[simp] theorem vectorRepB2_k (y : Y) :
    vectorRepB2 h01 h10 hω₀ hω₁ hgen (k D q y) =
      Matrix.diagonal fun a => q ^ D.pairing
        (![ω, ω - D.root 1, ω - D.root 0 - D.root 1, ω - 2 • D.root 0 - D.root 1,
          ω - 2 • D.root 0 - 2 • D.root 1] a) y :=
  IsWeightMatrixTuple.rep_k _ _ _ y

/-- The root vector `T₀(E₁)` of type `B₂` acts on the vector representation as
`q₀⁻² e₀₃ + e₁₄`. -/
@[simp]
theorem vectorRepB2_braidOperator_zero_e_one :
    vectorRepB2 h01 h10 hω₀ hω₁ hgen (braidOperator hgen 0 (e D q 1)) =
      !![0, 0, 0, (q ^ D.symmetrizer 0)⁻¹ ^ 2, 0; 0, 0, 0, 0, 1; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0] := by
  have hd := (hgen 0).sub_inv_ne_zero
  have h2 := quantumInteger_ne_zero (hgen 0) (r := 2) two_ne_zero
  rw [braidOperator_e_of_ne hgen zero_ne_one, h01, adStringE_def, qCommString_def, h01]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [sum_range_succ, quantumDividedPower_def, quantumFactorial_succ, pow_two, hd, h2]

/-- The root vector `T₁(E₀) = E₁E₀ - q₁⁻¹E₀E₁` of type `B₂` acts on the vector representation as
`[2] e₀₂ - q₁⁻¹ e₂₄`, with `[2]` at `q₀`. -/
@[simp]
theorem vectorRepB2_braidOperator_one_e_zero :
    vectorRepB2 h01 h10 hω₀ hω₁ hgen (braidOperator hgen 1 (e D q 0)) =
      !![0, 0, quantumInteger (q ^ D.symmetrizer 0) 2, 0, 0; 0, 0, 0, 0, 0;
        0, 0, 0, 0, -(q ^ D.symmetrizer 1)⁻¹; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0] := by
  rw [braidOperator_e, braidImage_e_of_cartan_eq_neg_one h10 (hgen 1).sub_inv_ne_zero]
  ext a b
  fin_cases a <;> fin_cases b <;> simp

end B2

end TauCeti.QuantizedEnvelopingAlgebra
