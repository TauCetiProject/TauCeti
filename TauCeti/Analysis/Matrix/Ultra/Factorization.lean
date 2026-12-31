/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Analysis.Matrix.Ultra.Mul
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Ring.TwistedCoboundary
import TauCeti.Analysis.Normed.Ring.UnitBall
import TauCeti.Topology.MetricSpace.Ultra.Prod

/-!
# Factorization of matrices near the identity

Let `φ₁ : R₁ →+* S` and `φ₂ : R₂ →+* S` be bounded homomorphisms of nonarchimedean Banach rings such
that every `y : S` is a sum `φ₁ x₁ + φ₂ x₂` with `‖x₁‖, ‖x₂‖ ≤ d * ‖y‖`. Then every
matrix over `S` near the identity is a product of an invertible matrix that comes from `R₁` and one
that comes from `R₂`. This is Cartan's lemma for a covering by two pieces, and it is the step that
trivializes a glueing datum of free modules after a small change of basis.

The file also has a version of the underlying approximation for two homomorphisms of matrix rings
and a closed additive submonoid `J`, which removes from a matrix near the identity everything but a
factor `1 + X` with `X ∈ J`. It is used to bring the matrix of a Frobenius into a form that extends
to a larger domain.

Matrices carry the elementwise sup norm (`Matrix.Norms.Elementwise`).

## Main results

* `Matrix.GeneralLinearGroup.exists_map_eq_mul_map`: for two bounded homomorphisms `f, g : A →+* B`
  such that every `y : B` is `f x - g x` with `‖x‖ ≤ C * ‖y‖`, a matrix `F` near the identity
  satisfies `f(h) = F * g(h)` for an invertible matrix `h` over `A`.
* `Matrix.GeneralLinearGroup.exists_mul_map_eq_map_mul_one_add`: a version for
  homomorphisms `f, g` of matrix rings and a closed additive submonoid `J` of the matrices over `B`,
  with `F * g U = f U * (1 + X)` for some `X ∈ J`.
* `Matrix.GeneralLinearGroup.exists_map_mul_map_eq`: the factorization, with an explicit bound for
  the distance to the identity and for the two factors.
* `Matrix.GeneralLinearGroup.exists_pos_forall_exists_map_mul_map_eq`: under the hypotheses of the
  factorization, one radius serves for matrices of every size.

## References

* K. S. Kedlaya, R. Liu, *Relative p-adic Hodge theory: Foundations*, Lemma 2.7.2 and, for
  `exists_mul_map_eq_map_mul_one_add`, the proof of Lemma 7.1.2.
-/

public section

open scoped Matrix.Norms.Elementwise MatrixGroups NNReal

namespace Matrix.GeneralLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A homomorphism with `‖f x‖ ≤ c * ‖x‖` multiplies the distance of a matrix to the identity by at
most `c`. -/
private theorem norm_map_sub_one_le {A B : Type*} [NormedCommRing A] [NormedCommRing B]
    {f : A →+* B} {c : ℝ} (hc : 0 ≤ c) (hf : ∀ x, ‖f x‖ ≤ c * ‖x‖) (h : GL n A) :
    ‖(map f h : Matrix n n B) - 1‖ ≤ c * ‖(h : Matrix n n A) - 1‖ := by
  have hX : (map f h : Matrix n n B) - 1 = ((h : Matrix n n A) - 1).map f := by
    rw [← RingHom.mapMatrix_apply, _root_.map_sub, _root_.map_one]
    ext i j
    simp
  rw [hX]
  exact norm_map_le_mul_norm _ f hc hf

/-- Let `f, g : A →+* B` be homomorphisms of ultrametric normed commutative rings, both bounded by
`M`, with `A` complete, such that every `y : B` has the form `f x - g x` with `‖x‖ ≤ C * ‖y‖`. If
`F` is a square matrix over `B` with `C * ‖F - 1‖ < 1` and `M * (C * ‖F - 1‖) < 1`, then
`f(h) = F * g(h)` for an invertible matrix `h` over `A` with `‖h - 1‖ ≤ C * ‖F - 1‖`. -/
theorem exists_map_eq_mul_map {A B : Type*} [NormedCommRing A] [IsUltrametricDist A]
    [CompleteSpace A] [NormedCommRing B] [IsUltrametricDist B] {f g : A →+* B} {M C : ℝ≥0}
    (hf : ∀ x, ‖f x‖ ≤ M * ‖x‖) (hg : ∀ x, ‖g x‖ ≤ M * ‖x‖)
    (hfg : ∀ y, ∃ x, f x - g x = y ∧ ‖x‖ ≤ C * ‖y‖) {F : Matrix n n B}
    (hF : C * ‖F - 1‖ < 1) (hF' : M * (C * ‖F - 1‖) < 1) :
    ∃ h : GL n A, ‖(h : Matrix n n A) - 1‖ ≤ C * ‖F - 1‖ ∧
      (map f h : Matrix n n B) = F * (map g h : Matrix n n B) := by
  let _ : NormedRing (Matrix n n A) := elementwiseNormedRing
  let _ : NormedRing (Matrix n n B) := elementwiseNormedRing
  choose s hs hsC using hfg
  obtain ⟨h, hh, hhF⟩ := RingHom.exists_units_map_eq_mul_map (f := f.mapMatrix (m := n))
    (g := g.mapMatrix) (C := C) (fun X ↦ norm_map_le_mul_norm X f M.coe_nonneg hf)
    (fun X ↦ norm_map_le_mul_norm X g M.coe_nonneg hg)
    (fun Y ↦ ⟨Y.map s, Matrix.ext fun i j ↦ by simpa using hs (Y i j),
      norm_map_le_mul_norm Y s C.coe_nonneg hsC⟩) hF hF'
  refine ⟨h, hh, Matrix.ext fun i j ↦ ?_⟩
  simpa [Matrix.mul_apply] using congr($hhF i j)

/-- **Matrices near the identity up to a closed submonoid of matrices.** Let `f` and `g` be
continuous homomorphisms from the ring of square matrices over `A` to the one over `B`, for a
complete ultrametric normed ring `A` and an ultrametric seminormed ring `B`, not necessarily
commutative. Let `J` be a closed additive submonoid of the matrices over `B`, and let `κ`,
`C * ‖F - 1‖` and `M * ‖F - 1‖` be less than one. Suppose that for every `ε ∈ (0, ‖F - 1‖]`, every
matrix `Y` with `‖Y‖ ≤ ε` is a sum `X + (f V - g V)` up to an error of norm at most `κ * ε`, where
`X ∈ J`, and where `X` has norm at most `ε`, `V` at most `C * ε`, and `f V` and `g V` at most
`M * ε`. Then `F * g U = f U * (1 + X)` for an invertible matrix `U` over `A` and some `X ∈ J`,
where `U - 1` has norm at most `C * ‖F - 1‖`, `f U - 1` and `g U - 1` have norm at most
`M * ‖F - 1‖`, and `X` has norm at most `‖F - 1‖`.

The homomorphisms need not be given by maps on entries: in the application to Frobenius modules, `g`
is such a map followed by conjugation with a diagonal matrix. -/
theorem exists_mul_map_eq_map_mul_one_add {A B : Type*} [NormedRing A] [IsUltrametricDist A]
    [CompleteSpace A] [SeminormedRing B] [IsUltrametricDist B] {f g : Matrix n n A →+* Matrix n n B}
    (hf : Continuous f) (hg : Continuous g) {J : AddSubmonoid (Matrix n n B)}
    (hJ : IsClosed (J : Set (Matrix n n B))) {F : Matrix n n B} {κ : ℝ} {C M : ℝ≥0}
    (hCF : C * ‖F - 1‖ < 1) (hMF : M * ‖F - 1‖ < 1) (hκ : κ < 1)
    (hfg : ∀ ε, 0 < ε → ε ≤ ‖F - 1‖ → ∀ Y : Matrix n n B, ‖Y‖ ≤ ε → ∃ X ∈ J, ∃ V : Matrix n n A,
      ‖X‖ ≤ ε ∧ ‖V‖ ≤ C * ε ∧ ‖f V‖ ≤ M * ε ∧ ‖g V‖ ≤ M * ε ∧ ‖Y - (X + (f V - g V))‖ ≤ κ * ε) :
    ∃ (U : GL n A), ∃ X ∈ J, F * g U = f U * (1 + X) ∧
      ‖(U : Matrix n n A) - 1‖ ≤ C * ‖F - 1‖ ∧ ‖f U - 1‖ ≤ M * ‖F - 1‖ ∧
      ‖g U - 1‖ ≤ M * ‖F - 1‖ ∧ ‖X‖ ≤ ‖F - 1‖ := by
  let _ : NormedRing (Matrix n n A) := elementwiseNormedRing
  let _ : SeminormedRing (Matrix n n B) := elementwiseSeminormedRing
  have : CompleteSpace (Matrix n n A) := Matrix.elementwiseCompleteSpace
  exact RingHom.exists_units_mul_map_eq_map_mul_one_add hf hg hJ hCF hMF hκ hfg le_rfl

section Factorization

variable {R₁ R₂ S : Type*} [NormedCommRing R₁] [IsUltrametricDist R₁] [CompleteSpace R₁]
  [NormedCommRing R₂] [IsUltrametricDist R₂] [CompleteSpace R₂]
  [NormedCommRing S] [IsUltrametricDist S] {φ₁ : R₁ →+* S} {φ₂ : R₂ →+* S} {M d : ℝ≥0}

/-- **Factorization of matrices near the identity.** Let `φ₁ : R₁ →+* S` and `φ₂ : R₂ →+* S` be
homomorphisms of ultrametric normed commutative rings, both bounded by `M`, with `R₁` and `R₂`
complete, such that every `y : S` is `φ₁ x₁ + φ₂ x₂` with `‖x₁‖ ≤ d * ‖y‖` and `‖x₂‖ ≤ d * ‖y‖`. If
`U` is a square matrix over `S` with `d * ‖U - 1‖ < 1` and `M * (d * ‖U - 1‖) < 1`, then
`U = φ₁(U₁) * φ₂(U₂)` for invertible matrices `U₁` over `R₁` and `U₂` over `R₂` at distance at most
`d * ‖U - 1‖` from the identity. -/
theorem exists_map_mul_map_eq (h₁ : ∀ x, ‖φ₁ x‖ ≤ M * ‖x‖) (h₂ : ∀ x, ‖φ₂ x‖ ≤ M * ‖x‖)
    (hφ : ∀ y, ∃ x₁ x₂, φ₁ x₁ + φ₂ x₂ = y ∧ ‖x₁‖ ≤ d * ‖y‖ ∧ ‖x₂‖ ≤ d * ‖y‖)
    {U : Matrix n n S} (hU : d * ‖U - 1‖ < 1) (hU' : M * (d * ‖U - 1‖) < 1) :
    ∃ (U₁ : GL n R₁) (U₂ : GL n R₂),
      ‖(U₁ : Matrix n n R₁) - 1‖ ≤ d * ‖U - 1‖ ∧
      ‖(U₂ : Matrix n n R₂) - 1‖ ≤ d * ‖U - 1‖ ∧
      (map φ₁ U₁ : Matrix n n S) * (map φ₂ U₂ : Matrix n n S) = U := by
  obtain ⟨h, hh, hhU⟩ := exists_map_eq_mul_map (f := φ₁.comp (RingHom.fst R₁ R₂))
    (g := φ₂.comp (RingHom.snd R₁ R₂)) (M := M) (C := d)
    (fun x ↦ (h₁ x.1).trans (by gcongr; exact norm_fst_le x))
    (fun x ↦ (h₂ x.2).trans (by gcongr; exact norm_snd_le x))
    (fun y ↦ by
      obtain ⟨x₁, x₂, hx, hx₁, hx₂⟩ := hφ y
      exact ⟨(x₁, -x₂), by simpa using hx, by simpa [Prod.norm_def] using ⟨hx₁, hx₂⟩⟩) hU hU'
  have hfst : ‖(map (RingHom.fst R₁ R₂) h : Matrix n n R₁) - 1‖ ≤ d * ‖U - 1‖ :=
    (norm_map_sub_one_le zero_le_one (fun x ↦ by simpa using norm_fst_le x) h).trans <| by
      rwa [one_mul]
  have hsnd : ‖(map (RingHom.snd R₁ R₂) h : Matrix n n R₂) - 1‖ ≤ d * ‖U - 1‖ :=
    (norm_map_sub_one_le zero_le_one (fun x ↦ by simpa using norm_snd_le x) h).trans <| by
      rwa [one_mul]
  refine ⟨map (RingHom.fst R₁ R₂) h, (map (RingHom.snd R₁ R₂) h)⁻¹, hfst, ?_, ?_⟩
  · let _ : NormedRing (Matrix n n R₂) := elementwiseNormedRing
    have hinv := TauCeti.norm_inverse_one_sub_sub_one
      (x := 1 - (map (RingHom.snd R₁ R₂) h : Matrix n n R₂))
      (by rw [norm_sub_rev]; exact hsnd.trans_lt hU)
    rw [sub_sub_cancel, Ring.inverse_unit, norm_sub_rev 1] at hinv
    exact hinv.trans_le hsnd
  · rw [map_inv, Units.mul_inv_eq_iff_eq_mul]
    rwa [map_comp, map_comp] at hhU

/-- **One radius for all sizes.** Let `φ₁ : R₁ →+* S` and `φ₂ : R₂ →+* S` be homomorphisms of
ultrametric normed commutative rings, both bounded by `M`, with `R₁` and `R₂` complete, such that
every `y : S` is `φ₁ x₁ + φ₂ x₂` with `‖x₁‖ ≤ d * ‖y‖` and `‖x₂‖ ≤ d * ‖y‖`. Then there is `c > 0`
such that every square matrix `U` over `S`, of any size, with `‖U - 1‖ < c` is a product
`φ₁(U₁) * φ₂(U₂)` with `U₁` invertible over `R₁` and `U₂` invertible over `R₂`. -/
theorem exists_pos_forall_exists_map_mul_map_eq (h₁ : ∀ x, ‖φ₁ x‖ ≤ M * ‖x‖)
    (h₂ : ∀ x, ‖φ₂ x‖ ≤ M * ‖x‖)
    (hφ : ∀ y, ∃ x₁ x₂, φ₁ x₁ + φ₂ x₂ = y ∧ ‖x₁‖ ≤ d * ‖y‖ ∧ ‖x₂‖ ≤ d * ‖y‖) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : Type*) [Fintype n] [DecidableEq n] (U : Matrix n n S),
      ‖U - 1‖ < c →
        ∃ (U₁ : GL n R₁) (U₂ : GL n R₂),
          (map φ₁ U₁ : Matrix n n S) * (map φ₂ U₂ : Matrix n n S) = U := by
  refine ⟨((M + 1) * (d + 1))⁻¹, by positivity, fun n _ _ U hU ↦ ?_⟩
  have h : ((M : ℝ) + 1) * ((d + 1) * ‖U - 1‖) < 1 := by
    rwa [← mul_assoc, ← lt_inv_mul_iff₀ (by positivity), mul_one]
  have h0 : (d : ℝ) * ‖U - 1‖ ≤ (d + 1) * ‖U - 1‖ := by
    gcongr; simp
  obtain ⟨U₁, U₂, -, -, hU₁₂⟩ := exists_map_mul_map_eq h₁ h₂ hφ (U := U)
    ((h0.trans (le_mul_of_one_le_left (by positivity) (by simp))).trans_lt h)
    ((mul_le_mul (by simp) h0 (by positivity) (by positivity)).trans_lt h)
  exact ⟨U₁, U₂, hU₁₂⟩

end Factorization

end Matrix.GeneralLinearGroup
