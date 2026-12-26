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
# Factorization of invertible matrices near the identity

Let `φ₁ : R₁ →+* S` and `φ₂ : R₂ →+* S` be bounded homomorphisms of nonarchimedean Banach rings such
that every `y : S` is a sum `φ₁ x₁ + φ₂ x₂` with `‖x₁‖, ‖x₂‖ ≤ d * ‖y‖`. Then every invertible
matrix over `S` near the identity is a product of an invertible matrix that comes from `R₁` and one
that comes from `R₂`. This is Cartan's lemma for a covering by two pieces, and it is the step that
trivializes a glueing datum of free modules after a small change of basis.

Matrices carry the elementwise sup norm (`Matrix.Norms.Elementwise`).

## Main results

* `Matrix.GeneralLinearGroup.exists_map_eq_mul_map`: for two bounded homomorphisms `f, g : A →+* B`
  such that every `y : B` is `f x - g x` with `‖x‖ ≤ C * ‖y‖`, a matrix `F` near the identity
  satisfies `f(h) = F * g(h)` for an invertible matrix `h` over `A`.
* `Matrix.GeneralLinearGroup.exists_map_mul_map_eq`: the factorization, with an explicit bound for
  the distance to the identity and for the two factors.
* `Matrix.GeneralLinearGroup.exists_pos_forall_exists_map_mul_map_eq`: under the hypotheses of the
  factorization, one radius serves for matrices of every size.

## References

* K. S. Kedlaya, R. Liu, *Relative p-adic Hodge theory: Foundations*, Lemma 2.7.2.
-/

public section

open scoped Matrix.Norms.Elementwise MatrixGroups NNReal

namespace Matrix.GeneralLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Let `f, g : A →+* B` be homomorphisms of ultrametric normed commutative rings, both bounded by
`M`, with `A` complete, such that every `y : B` has the form `f x - g x` with `‖x‖ ≤ C * ‖y‖`. If
`F` is an invertible matrix over `B` with `C * ‖F - 1‖ < 1` and `M * (C * ‖F - 1‖) < 1`, then
`f(h) = F * g(h)` for an invertible matrix `h` over `A` with `‖h - 1‖ ≤ C * ‖F - 1‖`. -/
theorem exists_map_eq_mul_map {A B : Type*} [NormedCommRing A] [IsUltrametricDist A]
    [CompleteSpace A] [NormedCommRing B] [IsUltrametricDist B] {f g : A →+* B} {M C : ℝ≥0}
    (hf : ∀ x, ‖f x‖ ≤ M * ‖x‖) (hg : ∀ x, ‖g x‖ ≤ M * ‖x‖)
    (hfg : ∀ y, ∃ x, f x - g x = y ∧ ‖x‖ ≤ C * ‖y‖) {F : GL n B}
    (hF : C * ‖(F : Matrix n n B) - 1‖ < 1) (hF' : M * (C * ‖(F : Matrix n n B) - 1‖) < 1) :
    ∃ h : GL n A, ‖(h : Matrix n n A) - 1‖ ≤ C * ‖(F : Matrix n n B) - 1‖ ∧
      map f h = F * map g h := by
  let _ : NormedRing (Matrix n n A) := elementwiseNormedRing
  let _ : NormedRing (Matrix n n B) := elementwiseNormedRing
  have hmap {f : A →+* B} (hf : ∀ x, ‖f x‖ ≤ M * ‖x‖) (X : Matrix n n A) :
      ‖f.mapMatrix X‖ ≤ M * ‖X‖ := by
    refine (norm_le_iff (by positivity)).2 fun i j ↦ (hf (X i j)).trans ?_
    gcongr
    exact norm_apply_le_norm X
  obtain ⟨h, hh, hhF⟩ := RingHom.exists_units_map_eq_mul_map (f := f.mapMatrix (m := n))
    (g := g.mapMatrix) (C := C) (hmap hf) (hmap hg) (fun Y ↦ by
      choose x hx hxC using fun i j ↦ hfg (Y i j)
      refine ⟨of x, Matrix.ext fun i j ↦ by simpa using hx i j,
        (norm_le_iff (by positivity)).2 fun i j ↦ (hxC i j).trans ?_⟩
      gcongr
      exact norm_apply_le_norm Y) hF hF'
  exact ⟨h, hh, Units.ext hhF⟩

section Factorization

variable {R₁ R₂ S : Type*} [NormedCommRing R₁] [IsUltrametricDist R₁] [CompleteSpace R₁]
  [NormedCommRing R₂] [IsUltrametricDist R₂] [CompleteSpace R₂]
  [NormedCommRing S] [IsUltrametricDist S] {φ₁ : R₁ →+* S} {φ₂ : R₂ →+* S} {M d : ℝ≥0}

/-- **Factorization of matrices near the identity.** Let `φ₁ : R₁ →+* S` and `φ₂ : R₂ →+* S` be
homomorphisms of ultrametric normed commutative rings, both bounded by `M`, with `R₁` and `R₂`
complete, such that every `y : S` is `φ₁ x₁ + φ₂ x₂` with `‖x₁‖ ≤ d * ‖y‖` and `‖x₂‖ ≤ d * ‖y‖`. If
`U` is an invertible matrix over `S` with `d * ‖U - 1‖ < 1` and `M * (d * ‖U - 1‖) < 1`, then
`U = φ₁(U₁) * φ₂(U₂)` for invertible matrices `U₁` over `R₁` and `U₂` over `R₂` at distance at most
`d * ‖U - 1‖` from the identity. -/
theorem exists_map_mul_map_eq (h₁ : ∀ x, ‖φ₁ x‖ ≤ M * ‖x‖) (h₂ : ∀ x, ‖φ₂ x‖ ≤ M * ‖x‖)
    (hφ : ∀ y, ∃ x₁ x₂, φ₁ x₁ + φ₂ x₂ = y ∧ ‖x₁‖ ≤ d * ‖y‖ ∧ ‖x₂‖ ≤ d * ‖y‖) {U : GL n S}
    (hU : d * ‖(U : Matrix n n S) - 1‖ < 1) (hU' : M * (d * ‖(U : Matrix n n S) - 1‖) < 1) :
    ∃ (U₁ : GL n R₁) (U₂ : GL n R₂),
      ‖(U₁ : Matrix n n R₁) - 1‖ ≤ d * ‖(U : Matrix n n S) - 1‖ ∧
      ‖(U₂ : Matrix n n R₂) - 1‖ ≤ d * ‖(U : Matrix n n S) - 1‖ ∧
      map φ₁ U₁ * map φ₂ U₂ = U := by
  obtain ⟨h, hh, hhU⟩ := exists_map_eq_mul_map (f := φ₁.comp (RingHom.fst R₁ R₂))
    (g := φ₂.comp (RingHom.snd R₁ R₂)) (M := M) (C := d)
    (fun x ↦ (h₁ x.1).trans (by gcongr; exact norm_fst_le x))
    (fun x ↦ (h₂ x.2).trans (by gcongr; exact norm_snd_le x))
    (fun y ↦ by
      obtain ⟨x₁, x₂, hx, hx₁, hx₂⟩ := hφ y
      exact ⟨(x₁, -x₂), by simpa using hx, by simpa [Prod.norm_def] using ⟨hx₁, hx₂⟩⟩) hU hU'
  have hij (i j : n) :=
    (norm_apply_le_norm ((h : Matrix n n (R₁ × R₂)) - 1) (i := i) (j := j)).trans hh
  have hfst : ‖(map (RingHom.fst R₁ R₂) h : Matrix n n R₁) - 1‖ ≤
      d * ‖(U : Matrix n n S) - 1‖ := by
    refine (norm_le_iff (by positivity)).2 fun i j ↦ le_trans ?_ (hij i j)
    simpa [Matrix.one_apply, apply_ite Prod.fst] using
      norm_fst_le (((h : Matrix n n (R₁ × R₂)) - 1) i j)
  have hsnd : ‖(map (RingHom.snd R₁ R₂) h : Matrix n n R₂) - 1‖ ≤
      d * ‖(U : Matrix n n S) - 1‖ := by
    refine (norm_le_iff (by positivity)).2 fun i j ↦ le_trans ?_ (hij i j)
    simpa [Matrix.one_apply, apply_ite Prod.snd] using
      norm_snd_le (((h : Matrix n n (R₁ × R₂)) - 1) i j)
  refine ⟨map (RingHom.fst R₁ R₂) h, (map (RingHom.snd R₁ R₂) h)⁻¹, hfst, ?_, ?_⟩
  · let _ : NormedRing (Matrix n n R₂) := elementwiseNormedRing
    have hinv := TauCeti.norm_inverse_one_sub_sub_one
      (x := 1 - (map (RingHom.snd R₁ R₂) h : Matrix n n R₂))
      (by rw [norm_sub_rev]; exact hsnd.trans_lt hU)
    rw [sub_sub_cancel, Ring.inverse_unit, norm_sub_rev 1] at hinv
    exact hinv.trans_le hsnd
  · rw [map_inv, mul_inv_eq_iff_eq_mul]
    rwa [map_comp, map_comp] at hhU

/-- **One radius for all sizes.** Let `φ₁ : R₁ →+* S` and `φ₂ : R₂ →+* S` be homomorphisms of
ultrametric normed commutative rings, both bounded by `M`, with `R₁` and `R₂` complete, such that
every `y : S` is `φ₁ x₁ + φ₂ x₂` with `‖x₁‖ ≤ d * ‖y‖` and `‖x₂‖ ≤ d * ‖y‖`. Then there is `c > 0`
such that every invertible matrix `U` over `S`, of any size, with `‖U - 1‖ < c` is a product
`φ₁(U₁) * φ₂(U₂)`. -/
theorem exists_pos_forall_exists_map_mul_map_eq (h₁ : ∀ x, ‖φ₁ x‖ ≤ M * ‖x‖)
    (h₂ : ∀ x, ‖φ₂ x‖ ≤ M * ‖x‖)
    (hφ : ∀ y, ∃ x₁ x₂, φ₁ x₁ + φ₂ x₂ = y ∧ ‖x₁‖ ≤ d * ‖y‖ ∧ ‖x₂‖ ≤ d * ‖y‖) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : Type*) [Fintype n] [DecidableEq n] (U : GL n S),
      ‖(U : Matrix n n S) - 1‖ < c →
        ∃ (U₁ : GL n R₁) (U₂ : GL n R₂), map φ₁ U₁ * map φ₂ U₂ = U := by
  refine ⟨((M + 1) * (d + 1))⁻¹, by positivity, fun n _ _ U hU ↦ ?_⟩
  have h : ((M : ℝ) + 1) * ((d + 1) * ‖(U : Matrix n n S) - 1‖) < 1 := by
    rwa [← mul_assoc, ← lt_inv_mul_iff₀ (by positivity), mul_one]
  have h0 : (d : ℝ) * ‖(U : Matrix n n S) - 1‖ ≤ (d + 1) * ‖(U : Matrix n n S) - 1‖ := by
    gcongr; simp
  obtain ⟨U₁, U₂, -, -, hU₁₂⟩ := exists_map_mul_map_eq h₁ h₂ hφ (U := U)
    ((h0.trans (le_mul_of_one_le_left (by positivity) (by simp))).trans_lt h)
    ((mul_le_mul (by simp) h0 (by positivity) (by positivity)).trans_lt h)
  exact ⟨U₁, U₂, hU₁₂⟩

end Factorization

end Matrix.GeneralLinearGroup
