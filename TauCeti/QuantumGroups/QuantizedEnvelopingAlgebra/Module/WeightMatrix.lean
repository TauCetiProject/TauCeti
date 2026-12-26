/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.WeightSupport.Submodule
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Serre.Presentation

/-!
# Matrix representations of the quantized enveloping algebra from weight bases

Let `v_a` be a basis of a vector space, with a weight `μ a ∈ X` for each basis vector, and let
`K_y v_a = q^⟨μ a, y⟩ v_a`. This file constructs representations of
`U = QuantizedEnvelopingAlgebra D q` in such a basis from matrices `e i`, `f i` for the generators
`Eᵢ`, `Fᵢ`. For `q ≠ 0`, the torus relations hold if `e i` and `f i` have weights `αᵢ` and `-αᵢ`.
The mixed relations say that `[e i, f i]` is diagonal with entries `[⟨μ a, hᵢ⟩]` at `qᵢ`, and that
`e i` commutes with `f j` for `i ≠ j`.

Let `i ≠ j`. The quantum Serre combination of `e i` and `e j` has weight `(1 - aᵢⱼ) αᵢ + αⱼ`. So it
is zero if no two of the weights `μ a` differ by this weight. When `aᵢⱼ = 0`, the quantum Serre
relation holds if `e i` and `e j` commute. For example, the condition on the weights holds for
`aᵢⱼ ≠ 0` if all the integers `⟨μ a, hᵢ⟩` are `0`, `1` or `-1`, because `(1 - aᵢⱼ) αᵢ + αⱼ` pairs
with `hᵢ` to `2 - aᵢⱼ ≥ 3`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.IsWeightMatrixTuple`: the conditions above on `μ`, `e`, `f`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsWeightMatrixTuple.rep`: the representation of `U` when
  `q ≠ 0` and no `qᵢ` is a root of unity.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.serreSum_eq_zero_of_mem_weightSubmodule`: the quantum Serre
  relation for matrices whose weights are too far apart.

## References

* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, AMS, 1996,
  Chapter 5A.
-/

public section

noncomputable section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K n : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [Fintype n] [DecidableEq n]
  {D : CartanDatum ι X Y} {q : K} {μ : n → X} {e f : ι → Matrix n n K}

/-- If `x i` and `x j` have weights `β` and `γ`, and no two of the weights `μ` differ by `n β + γ`
with `n = D.serreLength i j`, then the quantum Serre combination of `x i` and `x j` is zero. -/
theorem serreSum_eq_zero_of_mem_weightSubmodule {x : ι → Matrix n n K} {i j : ι} {β γ : X}
    (hi : x i ∈ Matrix.weightSubmodule K μ β) (hj : x j ∈ Matrix.weightSubmodule K μ γ)
    (h : ∀ a b, μ a ≠ μ b + (D.serreLength i j • β + γ)) : serreSum D q x i j = 0 := by
  refine Matrix.eq_zero_of_mem_weightSubmodule (μ := μ) ?_ fun a b hab =>
    h a b (sub_eq_iff_eq_add'.mp hab)
  rw [serreSum_eq_serreSumWithCoefficients]
  exact serreSumWithCoefficients_mem_graded D _ hi hj

variable (D q μ e f) in
/-- Matrices `e i`, `f i` that represent the generators `Eᵢ`, `Fᵢ` in a basis with weights `μ`:

* `e i` has weight `αᵢ` and `f i` has weight `-αᵢ`;
* `[e i, f i]` is the diagonal matrix with entries `[⟨μ a, hᵢ⟩]` at `qᵢ`, and `e i` commutes with
  `f j` for `i ≠ j`;
* if `aᵢⱼ = 0`, then `e i` commutes with `e j`, and `f i` with `f j`;
* if `i ≠ j` and `aᵢⱼ ≠ 0`, then no two of the weights `μ` differ by `(1 - aᵢⱼ) αᵢ + αⱼ`. -/
structure IsWeightMatrixTuple : Prop where
  e_mem : ∀ i, e i ∈ Matrix.weightSubmodule K μ (D.root i)
  f_mem : ∀ i, f i ∈ Matrix.weightSubmodule K μ (-D.root i)
  commutator_self : ∀ i, e i * f i - f i * e i = Matrix.diagonal fun a =>
    quantumInteger (q ^ D.symmetrizer i) (D.pairing (μ a) (D.coroot i))
  commute_e_f : ∀ i j, i ≠ j → Commute (e i) (f j)
  commute_e_e : ∀ i j, D.cartan i j = 0 → Commute (e i) (e j)
  commute_f_f : ∀ i j, D.cartan i j = 0 → Commute (f i) (f j)
  ne_add : ∀ i j, i ≠ j → D.cartan i j ≠ 0 →
    ∀ a b, μ a ≠ μ b + (D.serreLength i j • D.root i + D.root j)

namespace IsWeightMatrixTuple

/-- The quantum Serre relations for the `e i`. -/
theorem serreSum_e_eq_zero (h : IsWeightMatrixTuple D q μ e f) {i j : ι} (hij : i ≠ j) :
    serreSum D q e i j = 0 := by
  by_cases h0 : D.cartan i j = 0
  · rw [serreSum_of_cartan_eq_zero D q h0, (h.commute_e_e i j h0).eq, sub_self, smul_zero]
  · exact serreSum_eq_zero_of_mem_weightSubmodule (h.e_mem i) (h.e_mem j) (h.ne_add i j hij h0)

/-- The quantum Serre relations for the `f i`. -/
theorem serreSum_f_eq_zero (h : IsWeightMatrixTuple D q μ e f) {i j : ι} (hij : i ≠ j) :
    serreSum D q f i j = 0 := by
  by_cases h0 : D.cartan i j = 0
  · rw [serreSum_of_cartan_eq_zero D q h0, (h.commute_f_f i j h0).eq, sub_self, smul_zero]
  · refine serreSum_eq_zero_of_mem_weightSubmodule (h.f_mem i) (h.f_mem j) fun a b hab =>
      h.ne_add i j hij h0 b a ?_
    rw [hab, smul_neg]
    abel

/-- For `q ≠ 0`, the matrices `e i`, `f i` and the diagonal matrices with entries `q^⟨μ a, y⟩`
satisfy the relations of `WithoutSerre D q`. -/
def withoutSerreTuple (h : IsWeightMatrixTuple D q μ e f) (hq : q ≠ 0) :
    WithoutSerre.GeneratorTuple D q (Matrix n n K) where
  e := e
  f := f
  k y := Matrix.diagonal fun a => q ^ D.pairing (μ a) y
  k_zero := by simp
  k_mul_k y z := by simp [Matrix.diagonal_mul_diagonal, zpow_add₀ hq]
  conjugate_e y i := by
    simpa using Matrix.diagonal_mul_mul_diagonal_of_mem_weightSubmodule hq
      (D.pairing.flip y).toAddMonoidHom (h.e_mem i)
  conjugate_f y i := by
    simpa using Matrix.diagonal_mul_mul_diagonal_of_mem_weightSubmodule hq
      (D.pairing.flip y).toAddMonoidHom (h.f_mem i)
  commutator_self i := by
    rw [h.commutator_self, Matrix.diagonal_sub, ← Matrix.diagonal_smul]
    congr 1
    ext a
    simp [quantumInteger_def, div_eq_inv_mul, zpow_pairing_simpleTorus_eq]
  commutator_ne hij := sub_eq_zero.mpr (h.commute_e_f _ _ hij)

variable (h : IsWeightMatrixTuple D q μ e f) (hq : q ≠ 0)

@[simp] theorem withoutSerreTuple_e : (h.withoutSerreTuple hq).e = e := (rfl)
@[simp] theorem withoutSerreTuple_f : (h.withoutSerreTuple hq).f = f := (rfl)
@[simp] theorem withoutSerreTuple_k (y : Y) :
    (h.withoutSerreTuple hq).k y = Matrix.diagonal fun a => q ^ D.pairing (μ a) y := (rfl)

variable [DecidableEq ι] (hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i))

/-- **Representations of `U` from weight matrices.** Let `q ≠ 0`, let every `qᵢ` be not a root of
unity, and let `μ`, `e`, `f` satisfy `IsWeightMatrixTuple D q μ e f`. Then `Eᵢ ↦ e i`, `Fᵢ ↦ f i`,
`K_y ↦ diag(q^⟨μ a, y⟩)` is a representation of `U`. -/
def rep : QuantizedEnvelopingAlgebra D q →ₐ[K] Matrix n n K :=
  lift <| .ofSerre hgen (h.withoutSerreTuple hq)
    (fun _ _ hij => by rw [withoutSerreTuple_e]; exact h.serreSum_e_eq_zero hij)
    (fun _ _ hij => by rw [withoutSerreTuple_f]; exact h.serreSum_f_eq_zero hij)

@[simp] theorem rep_e (i : ι) : h.rep hq hgen (QuantizedEnvelopingAlgebra.e D q i) = e i := by
  rw [rep, lift_e, GeneratorTuple.ofSerre_toGeneratorTuple, withoutSerreTuple_e]
@[simp] theorem rep_f (i : ι) : h.rep hq hgen (QuantizedEnvelopingAlgebra.f D q i) = f i := by
  rw [rep, lift_f, GeneratorTuple.ofSerre_toGeneratorTuple, withoutSerreTuple_f]
@[simp] theorem rep_k (y : Y) :
    h.rep hq hgen (k D q y) = Matrix.diagonal fun a => q ^ D.pairing (μ a) y := by
  rw [rep, lift_k, GeneratorTuple.ofSerre_toGeneratorTuple, withoutSerreTuple_k]

end IsWeightMatrixTuple

end TauCeti.QuantizedEnvelopingAlgebra
