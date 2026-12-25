/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import TauCeti.NumberTheory.BinaryQuadraticForm.Content
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic.LinearCombination

/-!
# Projective zeros of a binary quadratic form

A binary quadratic form `Q = a x² + b x y + c y²` over a field `K` is homogeneous of degree two,
so whether it vanishes at a nonzero vector depends only on the line through that vector. Its
zeros therefore form a subset `TauCeti.BinaryQuadraticForm.projectiveZeros Q` of the projective
line `ℙ¹(K)`, realised as Mathlib's `Projectivization K (Fin 2 → K)`.

The zero form vanishes at every point. Over `K = 𝔽_p`, for an integral form `Q`, a point is a
projective zero of `Q` modulo `p` exactly when `M⁻¹ · Q` is integral for an integral
determinant-`p` matrix `M` whose `adj(M)ᵀ` modulo `p` has that point as its image
(`TauCeti.BinaryQuadraticForm.exists_map_eq_normalizedAction_inv_iff`).

Over a finite field `K` of odd characteristic, a nonzero form has `1 + χ(Δ)` projective zeros,
where `Δ = b² - 4 a c` is its discriminant and `χ` the quadratic character of `K`: none, one or
two according as `Δ` is a nonsquare, zero or a nonzero square. In the affine coordinate of
`ℙ¹(K) ≃ OnePoint K` the zeros are the roots of `Q(t, 1)`, plus the point at infinity when `a = 0`.
If `a ≠ 0`, the substitution `s = 2 a t + b` matches the roots with the square roots of `Δ`,
which Mathlib's `quadraticChar_card_sqrts` counts; if `a = 0` the form is `y (b x + c y)` and the
zeros are found directly. For the reduction modulo an odd prime `p` of an integral form, this
gives `1 + (Δ / p)` zeros when the form is `p`-primitive and all `p + 1` points otherwise.

## Main definitions

* `TauCeti.BinaryQuadraticForm.projectiveZeros Q`: the points of `ℙ¹(K)` on whose line `Q`
  vanishes.

## Main results

* `TauCeti.BinaryQuadraticForm.mk_mem_projectiveZeros_iff`: the class of a nonzero vector `v` is
  a zero exactly when `Q` vanishes at `v`.
* `TauCeti.BinaryQuadraticForm.projectiveZeros_zero`: every point is a zero of the zero form.
* `TauCeti.BinaryQuadraticForm.preimage_projectiveZeros`: the projective zeros in the affine
  coordinate of `OnePoint K`.
* `TauCeti.BinaryQuadraticForm.card_projectiveZeros`: over a finite field of odd characteristic,
  a nonzero form has `1 + χ(Δ)` projective zeros.
* `TauCeti.BinaryQuadraticForm.card_projectiveZeros_zero`: over `𝔽_q` the zero form has `q + 1`
  projective zeros.
* `TauCeti.BinaryQuadraticForm.card_projectiveZeros_map_of_isPPrimitive`,
  `TauCeti.BinaryQuadraticForm.card_projectiveZeros_map_of_not_isPPrimitive`: the reduction
  modulo an odd prime `p` of an integral form has `1 + (Δ / p)` projective zeros if the form is
  `p`-primitive, and `p + 1` otherwise.

## References

* F. Calegari and D. Geraghty, *Minimal modularity lifting for nonregular symplectic
  representations*, Duke Math. J. 169 (2020), §8.7, Lemma 8.21 and its proof (internal pagination
  pp. 72–73), which uses this count of zeros of a `p`-primitive form.
-/

public section

open scoped LinearAlgebra.Projectivization
open OnePoint

namespace TauCeti.BinaryQuadraticForm

variable {K : Type*} [Field K] (Q : BinaryQuadraticForm K)

/-- The **projective zeros** of the binary quadratic form `Q`: the points of the projective line
`ℙ¹(K)` whose line in `K²` the form vanishes on. Since `Q` is homogeneous this is tested on one
nonzero vector of the line (`TauCeti.BinaryQuadraticForm.mk_mem_projectiveZeros_iff`). -/
def projectiveZeros : Set (ℙ K (Fin 2 → K)) :=
  {x | ∀ v ∈ x.submodule, Q.eval (v 0) (v 1) = 0}

variable {Q}

/-- A point is a projective zero of `Q` when `Q` vanishes on its line. -/
theorem mem_projectiveZeros {x : ℙ K (Fin 2 → K)} :
    x ∈ Q.projectiveZeros ↔ ∀ v ∈ x.submodule, Q.eval (v 0) (v 1) = 0 :=
  Iff.rfl

/-- The class of a nonzero vector `v` is a projective zero of `Q` exactly when `Q` vanishes
at `v`. -/
@[simp]
theorem mk_mem_projectiveZeros_iff (v : Fin 2 → K) (hv : v ≠ 0) :
    Projectivization.mk K v hv ∈ Q.projectiveZeros ↔ Q.eval (v 0) (v 1) = 0 := by
  simp only [mem_projectiveZeros, Projectivization.submodule_mk, Submodule.mem_span_singleton,
    forall_exists_index, forall_apply_eq_imp_iff]
  refine ⟨fun h ↦ by simpa using h 1, fun h c ↦ ?_⟩
  rw [eval_def] at h
  simp only [Pi.smul_apply, smul_eq_mul, eval_def]
  linear_combination c ^ 2 * h

/-- Membership in the projective zeros can be tested on the chosen representative `x.rep`. -/
theorem mem_projectiveZeros_iff_eval_rep (x : ℙ K (Fin 2 → K)) :
    x ∈ Q.projectiveZeros ↔ Q.eval (x.rep 0) (x.rep 1) = 0 := by
  conv_lhs => rw [← x.mk_rep]
  exact mk_mem_projectiveZeros_iff _ _

/-- Every point of the projective line is a zero of the zero form. -/
@[simp]
theorem projectiveZeros_zero : (0 : BinaryQuadraticForm K).projectiveZeros = Set.univ :=
  Set.eq_univ_of_forall fun _ _ _ ↦ eval_zero _ _

/-! ### Affine coordinates on the projective line -/

/-- The finite point `[t : 1]` of the projective line is a zero of `Q` exactly when
`Q(t, 1) = a t² + b t + c` vanishes. -/
theorem coe_mem_projectiveZeros_iff [DecidableEq K] (t : K) :
    OnePoint.equivProjectivization K t ∈ Q.projectiveZeros ↔ Q.eval t 1 = 0 := by
  simp [OnePoint.equivProjectivization_apply_coe]

/-- The point at infinity `[1 : 0]` is a zero of `Q` exactly when its leading coefficient
`a` vanishes. -/
theorem infty_mem_projectiveZeros_iff [DecidableEq K] :
    OnePoint.equivProjectivization K ∞ ∈ Q.projectiveZeros ↔ Q.a = 0 := by
  rw [OnePoint.equivProjectivization_apply_infinity, mk_mem_projectiveZeros_iff]
  exact (eval_one_zero Q).symm ▸ Iff.rfl

/-- In the affine coordinate of `OnePoint K`, the projective zeros of `Q` are the roots
`t` of `Q(t, 1)`, together with the point at infinity exactly when `a = 0`. This includes the zero
form, whose affine roots are all of `K`. -/
theorem preimage_projectiveZeros [DecidableEq K] :
    OnePoint.equivProjectivization K ⁻¹' Q.projectiveZeros =
      ((↑) : K → OnePoint K) '' {t | Q.eval t 1 = 0} ∪ if Q.a = 0 then {∞} else ∅ := by
  ext x
  induction x using OnePoint.rec with
  | infty =>
    rw [Set.mem_preimage, infty_mem_projectiveZeros_iff]
    split_ifs <;> simp_all
  | coe t =>
    rw [Set.mem_preimage, coe_mem_projectiveZeros_iff]
    split_ifs <;> simp

/-- Over a finite field, the number of projective zeros of `Q` is the number of roots of
`Q(t, 1)` in `K`, plus one for the point at infinity when `a = 0`. -/
theorem card_projectiveZeros_eq_card_add [Finite K] [Decidable (Q.a = 0)] :
    Nat.card Q.projectiveZeros =
      Nat.card {t : K // Q.eval t 1 = 0} + if Q.a = 0 then 1 else 0 := by
  classical
  rw [Nat.card_coe_set_eq, ← Set.ncard_preimage_of_injective_subset_range
    (OnePoint.equivProjectivization K).injective (by simp), preimage_projectiveZeros]
  have hf := (Set.toFinite {t : K | Q.eval t 1 = 0}).image ((↑) : K → OnePoint K)
  split_ifs
  · rw [Set.union_singleton, Set.ncard_insert_of_notMem OnePoint.infty_notMem_image_coe hf,
      Set.ncard_image_of_injective _ OnePoint.coe_injective, ← Nat.card_coe_set_eq,
      Set.coe_ofPred]
  · rw [Set.union_empty, Set.ncard_image_of_injective _ OnePoint.coe_injective,
      ← Nat.card_coe_set_eq, Set.coe_ofPred, add_zero]

/-! ### The number of projective zeros over a finite field -/

/-- Over a finite field with `q` elements, the zero form has `q + 1` projective zeros, the points
of `ℙ¹(𝔽_q)`. -/
theorem card_projectiveZeros_zero [Finite K] :
    Nat.card (0 : BinaryQuadraticForm K).projectiveZeros = Nat.card K + 1 := by
  rw [projectiveZeros_zero, Nat.card_univ]
  exact Projectivization.card_of_finrank_two K _ (Module.finrank_fin_fun K)

/-- When `a ≠ 0` and `2 ≠ 0`, the substitution `s = 2 a t + b` identifies the roots `t` of
`Q(t, 1)` with the square roots `s` of the discriminant. -/
private def evalOneEqZeroEquivSqrts [NeZero (2 : K)] (ha : Q.a ≠ 0) :
    {t : K // Q.eval t 1 = 0} ≃ {s : K // s ^ 2 = Q.discrim} :=
  ((Equiv.mulLeft₀ (2 * Q.a) (mul_ne_zero two_ne_zero ha)).trans
      (Equiv.addRight Q.b)).subtypeEquiv fun t ↦ by
    rw [eval_def, discrim_def, mul_one, one_pow, mul_one, sq t,
      quadratic_eq_zero_iff_discrim_eq_sq ha]
    exact eq_comm

variable [Fintype K] [DecidableEq K]

/-- **The number of zeros of a binary quadratic form on `ℙ¹(𝔽_q)`.** Let `K` be a finite field
of odd characteristic and `Q = a x² + b x y + c y²` a nonzero binary quadratic form over `K`. Then
`Q` has `1 + χ(b² - 4 a c)` projective zeros, where `χ` is the quadratic character of `K`: there
are `0`, `1` or `2` zeros according as the discriminant is a nonsquare, zero, or a nonzero square.
For the zero form every one of the `q + 1` points is a zero
(`TauCeti.BinaryQuadraticForm.card_projectiveZeros_zero`). -/
theorem card_projectiveZeros (hK : ringChar K ≠ 2) (hQ : Q ≠ 0) :
    (Nat.card Q.projectiveZeros : ℤ) = quadraticChar K Q.discrim + 1 := by
  have : NeZero (2 : K) := ⟨Ring.two_ne_zero hK⟩
  rw [card_projectiveZeros_eq_card_add]
  by_cases ha : Q.a = 0
  · simp only [ha, ↓reduceIte, discrim_def, discrim, mul_zero, zero_mul, sub_zero]
    by_cases hb : Q.b = 0
    · -- `Q = c y²` with `c ≠ 0` has the single zero `[1 : 0]`, and discriminant `0`
      have hc : Q.c ≠ 0 := fun hc ↦ hQ (BinaryQuadraticForm.ext ha hb hc)
      have : IsEmpty {t : K // Q.eval t 1 = 0} :=
        ⟨fun ⟨t, ht⟩ ↦ hc (by simpa [eval_def, ha, hb] using ht)⟩
      simp [hb]
    · -- `Q = b x y + c y²` with `b ≠ 0` has the zeros `[1 : 0]` and `[-c/b : 1]`, and its
      -- discriminant `b²` is a nonzero square
      have : Unique {t : K // Q.eval t 1 = 0} :=
        { default := ⟨-Q.c / Q.b, by simp [eval_def, ha]; field_simp; ring⟩
          uniq := fun ⟨t, ht⟩ ↦ Subtype.ext <| by
            rw [eq_div_iff hb]
            simpa [eval_def, ha, add_eq_zero_iff_eq_neg, mul_comm] using ht }
      rw [Nat.card_unique, quadraticChar_sq_one' hb]
      norm_num
  · -- `a ≠ 0`: the affine roots correspond to the square roots of the discriminant
    simp only [ha, ↓reduceIte, add_zero]
    rw [Nat.card_congr (evalOneEqZeroEquivSqrts ha),
      ← quadraticChar_card_sqrts hK, ← Nat.card_eq_card_toFinset, Set.coe_ofPred]

/-! ### Reductions of integral forms -/

section Integral

variable {p : ℕ} [Fact p.Prime]

/-- **Projective zeros of a `p`-primitive form.** For an odd prime `p` and an integral binary
quadratic form `Q` not divisible by `p`, the reduction of `Q` modulo `p` has `1 + (Δ(Q) / p)`
zeros on `ℙ¹(𝔽_p)`, where `Δ(Q) = b² - 4 a c` is the discriminant of `Q` and `(· / p)` is the
Legendre symbol. -/
theorem card_projectiveZeros_map_of_isPPrimitive (hp : p ≠ 2) {Q : BinaryQuadraticForm ℤ}
    (hQ : Q.IsPPrimitive p) :
    (Nat.card (Q.map (Int.castRingHom (ZMod p))).projectiveZeros : ℤ) =
      legendreSym p Q.discrim + 1 := by
  rw [card_projectiveZeros ((ZMod.ringChar_zmod_n p).trans_ne hp)
      ((isPPrimitive_iff_map_ne_zero Q p).mp hQ), discrim_map, legendreSym, Int.coe_castRingHom]

/-- **Projective zeros of a form divisible by `p`.** If `p` divides every coefficient of the
integral binary quadratic form `Q`, its reduction modulo `p` vanishes at all `p + 1` points of
`ℙ¹(𝔽_p)`. -/
theorem card_projectiveZeros_map_of_not_isPPrimitive {Q : BinaryQuadraticForm ℤ}
    (hQ : ¬ Q.IsPPrimitive p) :
    Nat.card (Q.map (Int.castRingHom (ZMod p))).projectiveZeros = p + 1 := by
  rw [(isPPrimitive_iff_map_ne_zero Q p).not_left.mp hQ, card_projectiveZeros_zero,
    Nat.card_zmod]

end Integral

end TauCeti.BinaryQuadraticForm
