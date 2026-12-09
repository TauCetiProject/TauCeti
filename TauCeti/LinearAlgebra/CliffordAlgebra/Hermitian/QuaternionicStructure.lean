/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
import TauCeti.Analysis.InnerProductSpace.Conjugation
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthonormalBasis

/-!
# The quaternionic structure of a Hermitian Clifford module in dimension four

Let `V` be a Euclidean space of dimension four, `Q v = -‖v‖²`, and let `W` be a
finite-dimensional complex inner product space with a Clifford action
`ρ : CliffordAlgebra Q →ₐ[ℝ] End_ℂ W` by skew-adjoint generators, such as the model spinor module
of a `Spinᶜ` structure on a four-manifold. This file constructs a **quaternionic structure** of
`W` commuting with Clifford multiplication: a conjugate-linear isometric equivalence `j` with
`j (j w) = -w` and `j (c(v) w) = c(v) (j w)`
(`CliffordAlgebra.exists_quaternionicStructure_map_ι_comm`,
`CliffordAlgebra.quaternionicStructure`).
On the half-spinors `ℂ² ≅ ℍ`, right multiplication by the quaternion `j` is such a structure. When
`W` is irreducible, the one chosen here is unique up to a unit scalar (by Schur's lemma; not proved
here). It is the input of
charge conjugation of spinors `ψ ↦ j ψ`, which carries the Seiberg–Witten equations of a `Spinᶜ`
structure to those of its conjugate: the model half-spinor map
`Orientation.HalfSpinModel.conjEquiv`, the bundle map
`TauCeti.SpinCStructure.halfSpinorBundleChargeConjEquiv` and its involutivity modulo `-1`
(`TauCeti.SpinCStructure.chargeConjChargeConjEquiv_halfSpinorBundleChargeConjEquiv_eq_neg`) take
such a `j` as a hypothesis.

The construction applies to any four pairwise anticommuting skew-adjoint operators `c₀, …, c₃`
with `c_k² = -1` (`TauCeti.exists_quaternionicStructure_comm`), for instance Clifford
multiplication by an orthonormal basis; `W` need not be irreducible. Let `E` be the subspace of
the `y` with `c₂ y = -i c₀ y` and `c₃ y = i c₁ y`, on which `c₀ c₂ = i` and `c₁ c₃ = -i`. Then `W`
is the orthogonal sum of `E`, `c₁ E`, `c₀ E` and `c₀ c₁ E`, four isometric copies of `E` told apart
by the eigenvalues `±i` of `c₀ c₂` and `c₁ c₃`, and the projection onto `E` along the other three
is `P = (1 - i c₀ c₂ - c₀ c₁ c₂ c₃ + i c₁ c₃) / 4`. With the coordinatewise conjugation `σ` of an
orthonormal basis of `E` (`OrthonormalBasis.conjugation`) and `s = σ ∘ P`,

`j w = -s (c₀ c₁ w) - c₁ s (c₀ w) + c₀ s (c₁ w) - c₀ c₁ s w`;

in the coordinates `w = x₁ + c₁ x₂ + c₀ x₃ + c₀ c₁ x₄` with `xᵢ ∈ E`, `j` sends `(x₁, x₂, x₃, x₄)`
to `(σ x₄, σ x₃, -σ x₂, -σ x₁)`.

## Main results

* `TauCeti.exists_quaternionicStructure_comm`: four pairwise anticommuting skew-adjoint operators
  squaring to `-1` on a finite-dimensional complex inner product space commute with a
  quaternionic structure.
* `CliffordAlgebra.exists_quaternionicStructure_map_ι_comm`: a Hermitian Clifford module of a
  Euclidean four-space has a quaternionic structure commuting with Clifford multiplication.
* `CliffordAlgebra.quaternionicStructure`: such a quaternionic structure, with
  `CliffordAlgebra.quaternionicStructure_quaternionicStructure`,
  `CliffordAlgebra.quaternionicStructure_symm_apply`, `CliffordAlgebra.quaternionicStructure_map_ι`
  and its extension `CliffordAlgebra.quaternionicStructure_map` to all of the Clifford algebra.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter I, §4–§5 (the classification of Clifford algebras and modules).
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996 (charge conjugation).
-/

public section

open Complex
open scoped InnerProductSpace

namespace TauCeti

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {c : Fin 4 → W →ₗ[ℂ] W}

section Construction

variable (c)

/-- The common eigenspace `E = {y | c₂ y = -i c₀ y, c₃ y = i c₁ y}`. -/
private def qEigenspace : Submodule ℂ W :=
  LinearMap.ker (c 2 + I • c 0) ⊓ LinearMap.ker (c 3 - I • c 1)

/-- The projection `P = (1 - i c₀ c₂ - c₀ c₁ c₂ c₃ + i c₁ c₃) / 4` onto `qEigenspace c`. -/
private noncomputable def qProj : W →ₗ[ℂ] W :=
  (4 : ℂ)⁻¹ • (1 - I • (c 0 * c 2) - c 0 * c 1 * c 2 * c 3 + I • (c 1 * c 3))

variable {c}

private theorem mem_qEigenspace {y : W} :
    y ∈ qEigenspace c ↔ c 2 y = -(I • c 0 y) ∧ c 3 y = I • c 1 y := by
  simp [qEigenspace, add_eq_zero_iff_eq_neg, sub_eq_zero]

private theorem qProj_apply (w : W) :
    qProj c w = (4 : ℂ)⁻¹ • (w - I • c 0 (c 2 w) - c 0 (c 1 (c 2 (c 3 w))) +
      I • c 1 (c 3 w)) := by
  simp [qProj]

variable (hsq : ∀ k w, c k (c k w) = -w) (hlt : ∀ k l, l < k → ∀ w, c k (c l w) = -c l (c k w))

include hsq hlt

private theorem qProj_mem (w : W) : qProj c w ∈ qEigenspace c := by
  rw [mem_qEigenspace]
  constructor <;>
  · simp (disch := decide) only [qProj_apply, map_add, map_sub, map_smul, map_neg, hsq, hlt]
    match_scalars <;> grind [I_sq]

/-- On the eigenspace, the projection is the identity and kills the other three pieces. -/
private theorem qProj_of_mem {y : W} (hy : y ∈ qEigenspace c) :
    qProj c y = y ∧ qProj c (c 1 y) = 0 ∧ qProj c (c 0 y) = 0 ∧ qProj c (c 0 (c 1 y)) = 0 := by
  obtain ⟨h2, h3⟩ := mem_qEigenspace.1 hy
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp (disch := decide) only [qProj_apply, map_smul, map_neg, hsq, hlt, h2, h3]
    match_scalars; grind [I_sq]

/-- The four pieces of `W`: `w = P w - c₁ P (c₁ w) - c₀ P (c₀ w) - c₀ c₁ P (c₀ c₁ w)`. -/
private theorem qProj_decomp (w : W) :
    qProj c w - c 1 (qProj c (c 1 w)) - c 0 (qProj c (c 0 w)) -
      c 0 (c 1 (qProj c (c 0 (c 1 w)))) = w := by
  simp (disch := decide) only [qProj_apply, map_add, map_sub, map_smul, map_neg, hsq, hlt]
  match_scalars <;> grind [I_sq]

/-- Rewriting rules for the projection of the sorted Clifford words that are not among
`w, c₀ w, c₁ w, c₀ c₁ w`. -/
private theorem qProj_word (x : W) :
    qProj c (c 2 x) = I • qProj c (c 0 x) ∧ qProj c (c 3 x) = (-I) • qProj c (c 1 x) ∧
      qProj c (c 0 (c 2 x)) = I • qProj c x ∧
      qProj c (c 0 (c 3 x)) = (-I) • qProj c (c 0 (c 1 x)) ∧
      qProj c (c 1 (c 2 x)) = (-I) • qProj c (c 0 (c 1 x)) ∧
      qProj c (c 1 (c 3 x)) = (-I) • qProj c x ∧
      qProj c (c 0 (c 1 (c 2 x))) = (-I) • qProj c (c 1 x) ∧
      qProj c (c 0 (c 1 (c 3 x))) = (-I) • qProj c (c 0 x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp (disch := decide) only [qProj_apply, map_neg, hsq, hlt]
    match_scalars <;> grind [I_sq]

omit hsq hlt

section Conj

variable [FiniteDimensional ℂ W]

variable (c) in
/-- The conjugate-linear map `s = σ ∘ P`, for the coordinatewise conjugation `σ` of an
orthonormal basis of the eigenspace. -/
private noncomputable def qConj : W →ₗ⋆[ℂ] W :=
  (qEigenspace c).subtype.comp
    ((stdOrthonormalBasis ℂ (qEigenspace c)).conjugation.toLinearEquiv.toLinearMap.comp
      ((qProj c).codRestrict (qEigenspace c) (qProj_mem hsq hlt)))

include hsq hlt

private theorem qConj_apply (w : W) :
    qConj c hsq hlt w = ((stdOrthonormalBasis ℂ (qEigenspace c)).conjugation
      ⟨qProj c w, qProj_mem hsq hlt w⟩ : W) :=
  rfl

private theorem qConj_mem (w : W) : qConj c hsq hlt w ∈ qEigenspace c := by
  rw [qConj_apply]
  exact Submodule.coe_mem _

private theorem norm_qConj (w : W) : ‖qConj c hsq hlt w‖ = ‖qProj c w‖ := by
  rw [qConj_apply, Submodule.norm_coe, LinearIsometryEquiv.norm_map]
  exact (Submodule.norm_coe _).symm

/-- `s` only sees the projection: if `P x = a P y` then `s x = conj a • s y`. -/
private theorem qConj_eq_smul {x y : W} {a : ℂ} (h : qProj c x = a • qProj c y) :
    qConj c hsq hlt x = starRingEnd ℂ a • qConj c hsq hlt y := by
  have he : (⟨qProj c x, qProj_mem hsq hlt x⟩ : qEigenspace c) =
      a • ⟨qProj c y, qProj_mem hsq hlt y⟩ := Subtype.ext h
  rw [qConj_apply, qConj_apply, he, LinearIsometryEquiv.map_smulₛₗ, Submodule.coe_smul]

private theorem qConj_eq_zero {x : W} (h : qProj c x = 0) : qConj c hsq hlt x = 0 := by
  rw [qConj_eq_smul hsq hlt (y := x) (a := 0) (by rw [h, zero_smul]), map_zero, zero_smul]

/-- On the eigenspace `s` is an involution and kills the other three pieces. -/
private theorem qConj_qConj (w : W) :
    qConj c hsq hlt (qConj c hsq hlt w) = qProj c w ∧
      qConj c hsq hlt (c 1 (qConj c hsq hlt w)) = 0 ∧
      qConj c hsq hlt (c 0 (qConj c hsq hlt w)) = 0 ∧
      qConj c hsq hlt (c 0 (c 1 (qConj c hsq hlt w))) = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := qProj_of_mem hsq hlt (qConj_mem hsq hlt w)
  refine ⟨?_, qConj_eq_zero hsq hlt h1, qConj_eq_zero hsq hlt h2, qConj_eq_zero hsq hlt h3⟩
  set σ := (stdOrthonormalBasis ℂ (qEigenspace c)).conjugation
  have he : (⟨qProj c (qConj c hsq hlt w), qProj_mem hsq hlt _⟩ : qEigenspace c) =
      σ ⟨qProj c w, qProj_mem hsq hlt w⟩ := Subtype.ext (h0.trans (qConj_apply hsq hlt w))
  rw [qConj_apply, he, OrthonormalBasis.conjugation_conjugation]

/-- The rewriting rules of `qProj_word`, read through `s`. -/
private theorem qConj_word (x : W) :
    qConj c hsq hlt (c 2 x) = -(I • qConj c hsq hlt (c 0 x)) ∧
      qConj c hsq hlt (c 3 x) = I • qConj c hsq hlt (c 1 x) ∧
      qConj c hsq hlt (c 0 (c 2 x)) = -(I • qConj c hsq hlt x) ∧
      qConj c hsq hlt (c 0 (c 3 x)) = I • qConj c hsq hlt (c 0 (c 1 x)) ∧
      qConj c hsq hlt (c 1 (c 2 x)) = I • qConj c hsq hlt (c 0 (c 1 x)) ∧
      qConj c hsq hlt (c 1 (c 3 x)) = I • qConj c hsq hlt x ∧
      qConj c hsq hlt (c 0 (c 1 (c 2 x))) = I • qConj c hsq hlt (c 1 x) ∧
      qConj c hsq hlt (c 0 (c 1 (c 3 x))) = I • qConj c hsq hlt (c 0 x) := by
  obtain ⟨h2, h3, h02, h03, h12, h13, h012, h013⟩ := qProj_word hsq hlt x
  exact ⟨by simpa using qConj_eq_smul hsq hlt h2, by simpa using qConj_eq_smul hsq hlt h3,
    by simpa using qConj_eq_smul hsq hlt h02, by simpa using qConj_eq_smul hsq hlt h03,
    by simpa using qConj_eq_smul hsq hlt h12, by simpa using qConj_eq_smul hsq hlt h13,
    by simpa using qConj_eq_smul hsq hlt h012, by simpa using qConj_eq_smul hsq hlt h013⟩

variable (c) in
/-- The quaternionic structure `j w = -s (c₀ c₁ w) - c₁ s (c₀ w) + c₀ s (c₁ w) - c₀ c₁ s w`. -/
private noncomputable def qStruct : W →ₗ⋆[ℂ] W :=
  -(qConj c hsq hlt).comp (c 0 * c 1) - (c 1).comp ((qConj c hsq hlt).comp (c 0)) +
    (c 0).comp ((qConj c hsq hlt).comp (c 1)) - (c 0 * c 1).comp (qConj c hsq hlt)

private theorem qStruct_apply (w : W) :
    qStruct c hsq hlt w = -qConj c hsq hlt (c 0 (c 1 w)) - c 1 (qConj c hsq hlt (c 0 w)) +
      c 0 (qConj c hsq hlt (c 1 w)) - c 0 (c 1 (qConj c hsq hlt w)) :=
  rfl

private theorem qStruct_comm (w : W) :
    qStruct c hsq hlt (c 0 w) = c 0 (qStruct c hsq hlt w) ∧
      qStruct c hsq hlt (c 1 w) = c 1 (qStruct c hsq hlt w) ∧
      qStruct c hsq hlt (c 2 w) = c 2 (qStruct c hsq hlt w) ∧
      qStruct c hsq hlt (c 3 w) = c 3 (qStruct c hsq hlt w) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp (disch := decide) only [qStruct_apply, map_add, map_sub, map_smul, map_neg, hsq, hlt,
      qConj_word hsq hlt, fun v ↦ mem_qEigenspace.1 (qConj_mem hsq hlt (c := c) v)]
    match_scalars <;> grind [I_sq]

private theorem qStruct_qStruct (w : W) : qStruct c hsq hlt (qStruct c hsq hlt w) = -w := by
  conv_rhs => rw [← qProj_decomp hsq hlt w]
  simp (disch := decide) only [qStruct_apply, map_add, map_sub, map_neg, map_zero, hsq, hlt,
    qConj_qConj hsq hlt]
  abel

variable (hadj : ∀ k, LinearMap.adjoint (c k) = -c k)

omit hsq hlt in
include hadj in
/-- The generators are skew-adjoint. -/
private theorem inner_apply_left (k : Fin 4) (x y : W) : ⟪c k x, y⟫_ℂ = -⟪x, c k y⟫_ℂ := by
  rw [← LinearMap.adjoint_inner_right, hadj, LinearMap.neg_apply, inner_neg_right]

omit hlt in
include hadj in
private theorem norm_apply (k : Fin 4) (x : W) : ‖c k x‖ = ‖x‖ :=
  (LinearMap.norm_map_iff_inner_map_map (c k)).2
    (fun x y ↦ by rw [inner_apply_left hadj, hsq, inner_neg_right, neg_neg]) x

omit hsq in
include hadj in
/-- Eigenvectors of the skew-adjoint product `c_k c_l` with eigenvalues `a`, `b` such that
`conj a + b ≠ 0` are orthogonal. -/
private theorem inner_eq_zero_of_eigen {k l : Fin 4} (hkl : k < l) {x y : W} {a b : ℂ}
    (hab : starRingEnd ℂ a + b ≠ 0) (hx : c k (c l x) = a • x) (hy : c k (c l y) = b • y) :
    ⟪x, y⟫_ℂ = 0 := by
  have key : ⟪c k (c l x), y⟫_ℂ = -⟪x, c k (c l y)⟫_ℂ := by
    rw [inner_apply_left hadj, inner_apply_left hadj, hlt l k hkl, inner_neg_right, neg_neg]
  rw [hx, hy, inner_smul_left, inner_smul_right, ← sub_eq_zero, sub_neg_eq_add, ← add_mul] at key
  exact (mul_eq_zero.1 key).resolve_left hab

include hadj in
/-- The four pieces `E`, `c₁ E`, `c₀ E`, `c₀ c₁ E` are orthogonal copies of `E`. -/
private theorem norm_sq_add_pieces {z₁ z₂ z₃ z₄ : W} (h₁ : z₁ ∈ qEigenspace c)
    (h₂ : z₂ ∈ qEigenspace c) (h₃ : z₃ ∈ qEigenspace c) (h₄ : z₄ ∈ qEigenspace c) :
    ‖z₁ + c 1 z₂ + c 0 z₃ + c 0 (c 1 z₄)‖ ^ 2 =
      ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 + ‖z₃‖ ^ 2 + ‖z₄‖ ^ 2 := by
  obtain ⟨h₁2, h₁3⟩ := mem_qEigenspace.1 h₁
  obtain ⟨h₂2, h₂3⟩ := mem_qEigenspace.1 h₂
  obtain ⟨h₃2, h₃3⟩ := mem_qEigenspace.1 h₃
  obtain ⟨h₄2, h₄3⟩ := mem_qEigenspace.1 h₄
  have h02 : (0 : Fin 4) < 2 := by decide
  have h13 : (1 : Fin 4) < 3 := by decide
  -- the eigenvalues of `c₀ c₂` and `c₁ c₃` on the four pieces are `(i, -i)`, `(i, i)`,
  -- `(-i, -i)` and `(-i, i)`
  have e₁ : c 0 (c 2 z₁) = I • z₁ ∧ c 1 (c 3 z₁) = (-I) • z₁ := by
    constructor <;>
    · simp only [map_smul, map_neg, hsq, h₁2, h₁3]
      match_scalars; grind [I_sq]
  have e₂ : c 0 (c 2 (c 1 z₂)) = I • c 1 z₂ ∧ c 1 (c 3 (c 1 z₂)) = I • c 1 z₂ := by
    constructor <;>
    · simp (disch := decide) only [map_smul, map_neg, hsq, hlt, h₂2, h₂3]
      match_scalars; grind [I_sq]
  have e₃ : c 0 (c 2 (c 0 z₃)) = (-I) • c 0 z₃ ∧ c 1 (c 3 (c 0 z₃)) = (-I) • c 0 z₃ := by
    constructor <;>
    · simp (disch := decide) only [map_smul, map_neg, hsq, hlt, h₃2, h₃3]
      match_scalars; grind [I_sq]
  have e₄ : c 0 (c 2 (c 0 (c 1 z₄))) = (-I) • c 0 (c 1 z₄) ∧
      c 1 (c 3 (c 0 (c 1 z₄))) = I • c 0 (c 1 z₄) := by
    constructor <;>
    · simp (disch := decide) only [map_smul, map_neg, hsq, hlt, h₄2, h₄3]
      match_scalars; grind [I_sq]
  have hI : starRingEnd ℂ I + -I ≠ 0 := by simp [I_ne_zero]
  have hI' : starRingEnd ℂ (-I) + I ≠ 0 := by simp [I_ne_zero]
  have o₁₂ := inner_eq_zero_of_eigen hlt hadj h13 hI' e₁.2 e₂.2
  have o₁₃ := inner_eq_zero_of_eigen hlt hadj h02 hI e₁.1 e₃.1
  have o₁₄ := inner_eq_zero_of_eigen hlt hadj h02 hI e₁.1 e₄.1
  have o₂₃ := inner_eq_zero_of_eigen hlt hadj h02 hI e₂.1 e₃.1
  have o₂₄ := inner_eq_zero_of_eigen hlt hadj h02 hI e₂.1 e₄.1
  have o₃₄ := inner_eq_zero_of_eigen hlt hadj h13 hI' e₃.2 e₄.2
  simp only [sq]
  rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _
      (by rw [inner_add_left, inner_add_left, o₁₄, o₂₄, o₃₄]; simp),
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _
      (by rw [inner_add_left, o₁₃, o₂₃, add_zero]),
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _ o₁₂, norm_apply hsq hadj,
    norm_apply hsq hadj, norm_apply hsq hadj, norm_apply hsq hadj]

include hadj in
private theorem norm_qStruct (w : W) : ‖qStruct c hsq hlt w‖ = ‖w‖ := by
  have hm := qConj_mem hsq hlt (c := c)
  have hj : qStruct c hsq hlt w = -qConj c hsq hlt (c 0 (c 1 w)) + c 1 (-qConj c hsq hlt (c 0 w)) +
      c 0 (qConj c hsq hlt (c 1 w)) + c 0 (c 1 (-qConj c hsq hlt w)) := by
    rw [qStruct_apply, map_neg, map_neg, map_neg]
    abel
  have hw : w = qProj c w + c 1 (-qProj c (c 1 w)) + c 0 (-qProj c (c 0 w)) +
      c 0 (c 1 (-qProj c (c 0 (c 1 w)))) := by
    conv_lhs => rw [← qProj_decomp hsq hlt w]
    rw [map_neg, map_neg, map_neg, map_neg]
    abel
  have hp := qProj_mem hsq hlt (c := c)
  have key : ‖qStruct c hsq hlt w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [hj, norm_sq_add_pieces hsq hlt hadj (neg_mem (hm _)) (neg_mem (hm _)) (hm _)
      (neg_mem (hm _))]
    conv_rhs => rw [hw, norm_sq_add_pieces hsq hlt hadj (hp _) (neg_mem (hp _)) (neg_mem (hp _))
      (neg_mem (hp _))]
    simp only [norm_neg, norm_qConj]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 key

end Conj

end Construction

/-- **A quaternionic structure commuting with four anticommuting operators.** Let
`c₀, c₁, c₂, c₃` be skew-adjoint operators on a finite-dimensional complex inner product space
with `c_k² = -1` that anticommute pairwise, for instance Clifford multiplication by an orthonormal
basis of a Euclidean four-space. Then there is a conjugate-linear isometric equivalence `j` with
`j² = -1` commuting with every `c_k`. -/
theorem exists_quaternionicStructure_comm [FiniteDimensional ℂ W] (hsq : ∀ k, c k * c k = -1)
    (hanti : ∀ k l, k ≠ l → c k * c l = -(c l * c k))
    (hadj : ∀ k, LinearMap.adjoint (c k) = -c k) :
    ∃ j : W ≃ₗᵢ⋆[ℂ] W, (∀ w, j (j w) = -w) ∧ ∀ k w, j (c k w) = c k (j w) := by
  have hsq' (k : Fin 4) (w : W) : c k (c k w) = -w := by
    simpa using LinearMap.congr_fun (hsq k) w
  have hlt (k l : Fin 4) (hlk : l < k) (w : W) : c k (c l w) = -c l (c k w) := by
    simpa using LinearMap.congr_fun (hanti k l hlk.ne') w
  have hjj := qStruct_qStruct hsq' hlt (c := c)
  let e : W ≃ₗ⋆[ℂ] W :=
    { qStruct c hsq' hlt with
      invFun := fun w ↦ -qStruct c hsq' hlt w
      left_inv := fun w ↦ by simp [hjj]
      right_inv := fun w ↦ by simp [hjj] }
  refine ⟨⟨e, norm_qStruct hsq' hlt hadj⟩, hjj, fun k w ↦ ?_⟩
  have h := qStruct_comm hsq' hlt (c := c) w
  fin_cases k
  exacts [h.1, h.2.1, h.2.2.1, h.2.2.2]

end TauCeti

namespace CliffordAlgebra

open Module TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))

include hQ hρ in
/-- **The quaternionic structure of a Hermitian Clifford module in dimension four.** A complex
inner product space `W` with a Clifford action `ρ` of a Euclidean four-space, for
`Q v = -‖v‖²` and skew-adjoint generators, carries a conjugate-linear isometric equivalence `j`
with `j² = -1` that commutes with Clifford multiplication. -/
theorem exists_quaternionicStructure_map_ι_comm :
    ∃ j : W ≃ₗᵢ⋆[ℂ] W, (∀ w, j (j w) = -w) ∧ ∀ v w, j (ρ (ι Q v) w) = ρ (ι Q v) (j w) := by
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ 3
  let e : OrthonormalBasis (Fin 4) ℝ V := (stdOrthonormalBasis ℝ V).reindex (finCongr Fact.out)
  obtain ⟨j, hjj, hj⟩ := exists_quaternionicStructure_comm (c := fun k ↦ ρ (ι Q (e k)))
    (fun k ↦ LinearMap.ext (e.map_ι_apply_map_ι_apply hQ ρ k))
    (fun k l hkl ↦ LinearMap.ext (e.map_ι_apply_map_ι_apply_comm hQ ρ hkl))
    (fun k ↦ hρ (e k))
  refine ⟨j, hjj, fun v w ↦ ?_⟩
  rw [e.map_ι_apply_eq_sum ρ v w, e.map_ι_apply_eq_sum ρ v (j w)]
  simp only [map_sum, map_real_smul j j.continuous, hj]

/-- A quaternionic structure of the Hermitian Clifford module `W` commuting with Clifford
multiplication, chosen by `exists_quaternionicStructure_map_ι_comm`. -/
noncomputable def quaternionicStructure : W ≃ₗᵢ⋆[ℂ] W :=
  (exists_quaternionicStructure_map_ι_comm hQ ρ hρ).choose

/-- The quaternionic structure squares to `-1`. -/
@[simp]
theorem quaternionicStructure_quaternionicStructure (w : W) :
    quaternionicStructure hQ ρ hρ (quaternionicStructure hQ ρ hρ w) = -w :=
  (exists_quaternionicStructure_map_ι_comm hQ ρ hρ).choose_spec.1 w

/-- The inverse of the quaternionic structure is its negative. -/
@[simp]
theorem quaternionicStructure_symm_apply (w : W) :
    (quaternionicStructure hQ ρ hρ).symm w = -quaternionicStructure hQ ρ hρ w :=
  (LinearIsometryEquiv.symm_apply_eq _).2 (by simp)

/-- The quaternionic structure commutes with Clifford multiplication. -/
theorem quaternionicStructure_map_ι (v : V) (w : W) :
    quaternionicStructure hQ ρ hρ (ρ (ι Q v) w) = ρ (ι Q v) (quaternionicStructure hQ ρ hρ w) :=
  (exists_quaternionicStructure_map_ι_comm hQ ρ hρ).choose_spec.2 v w

/-- The quaternionic structure commutes with the action of every element of the Clifford
algebra. -/
theorem quaternionicStructure_map (x : CliffordAlgebra Q) (w : W) :
    quaternionicStructure hQ ρ hρ (ρ x w) = ρ x (quaternionicStructure hQ ρ hρ w) := by
  set j := quaternionicStructure hQ ρ hρ
  induction x using CliffordAlgebra.induction generalizing w with
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one, map_real_smul j j.continuous]
  | ι v => exact quaternionicStructure_map_ι hQ ρ hρ v w
  | mul x y hx hy => rw [map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hx, hy]
  | add x y hx hy => rw [map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hx, hy]

end CliffordAlgebra
