/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Trace.Basic

/-!
# Normal form and trace identity for two intertwining 2 × 2 matrices

Let `N` and `Φ` be matrices over a commutative ring with `N ^ 2 = 0` and
`Φ * N = q • (N * Φ)`. If the upper right entry of `N` is a unit, the basis
`(N e₂, e₂)` puts `Φ` in upper triangular form with diagonal `(qδ, δ)`. This gives
`q * (tr Φ)² = (1 + q)² * det Φ` without dividing by `q` or `1 + q`. The same identity holds when
any entry of `N` is a unit, since an off-diagonal entry is then a unit too.

Conversely the entries of the normal form are free: the pairs `(N, Φ)` correspond, naturally in the
ring, to the quadruples `(a, b, δ, z)` with `b` a unit, where `(a, b)` is the top row of `N` and
`!![q * δ, z; 0, δ]` is the matrix of `Φ` in the basis `(N e₂, e₂)`.

In the motivating application, `1 + N` represents a generator of tame inertia and `Φ`
represents arithmetic Frobenius. Tame conjugation gives the displayed relation with
`q` the size of the residue field.

## Main definitions

* `Matrix.intertwiningPairsFinTwo q`: the pairs `(N, Φ)` as above.
* `Matrix.intertwiningPairsFinTwoEquiv q`: their coordinates `(a, b, δ, z)`.

## Main results

* `Matrix.exists_conj_eq_of_mul_eq_smul_mul_fin_two`: the normal form.
* `Matrix.mul_trace_sq_eq_of_mul_eq_smul_mul_fin_two`: the trace identity.
* `Matrix.intertwiningPairsFinTwoEquiv_map`: the coordinates are natural in the ring.

## References

This generalizes the matrix argument in CaptainSude, *Every elliptic curve over a CM number
field is modular* (v1.0.0, 2026), Lemma 3.1 and its proof, to arbitrary commutative rings.
-/

public section

namespace Matrix

/-- If `N ^ 2 = 0`, `N 0 1` is a unit and `Φ * N = q • (N * Φ)`, then `(N e₂, e₂)` is a
basis in which `N` is the upper matrix unit and `Φ` is upper triangular with diagonal
`(q * δ, δ)`. -/
theorem exists_conj_eq_of_mul_eq_smul_mul_fin_two {R : Type*} [CommRing R]
    {Φ N : Matrix (Fin 2) (Fin 2) R} {q : R} (hN : N ^ 2 = 0) (hu : IsUnit (N 0 1))
    (hΦ : Φ * N = q • (N * Φ)) :
    let P := !![N 0 1, 0; N 1 1, 1]
    IsUnit P ∧ N * P = P * !![0, 1; 0, 0] ∧
      ∃ δ z : R, P⁻¹ * Φ * P = !![q * δ, z; 0, δ] := by
  intro P
  let E : Matrix (Fin 2) (Fin 2) R := !![0, 1; 0, 0]
  have hd : IsUnit P.det := by simpa [P, det_fin_two_of] using hu
  have hP : IsUnit P := P.isUnit_iff_isUnit_det.mpr hd
  -- The columns of N * P are zero and N e₂.
  have hNP : N * P = P * E := by
    ext i j
    have hi := congrArg (fun A : Matrix (Fin 2) (Fin 2) R ↦ A i 1) hN
    simp only [pow_two, Matrix.mul_apply, Fin.sum_univ_two] at hi ⊢
    fin_cases j
    · fin_cases i <;> simpa [P, E] using hi
    · fin_cases i <;> simp [P, E]
  let F := P⁻¹ * Φ * P
  have hPF : P * F = Φ * P := by
    unfold F
    rw [← Matrix.mul_assoc, mul_nonsing_inv_cancel_left P Φ hd]
  have hFE : F * E = q • (E * F) := by
    have hf : SemiconjBy P F Φ := hPF
    have he : SemiconjBy P E N := hNP.symm
    apply hP.mul_right_inj.mp
    rw [(hf.mul_right he).eq, ((he.mul_right hf).smul_right q).eq, hΦ]
  have hentry (i j : Fin 2) := congrArg (fun A : Matrix (Fin 2) (Fin 2) R ↦ A i j) hFE
  simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul] at hentry
  have h10 : F 1 0 = 0 := by
    simpa [E] using
      hentry 1 1
  have h00 : F 0 0 = q * F 1 1 := by
    simpa [E] using
      hentry 0 1
  refine ⟨hP, hNP, F 1 1, F 0 1, ?_⟩
  simpa only [h10, h00] using Matrix.eta_fin_two F

/-- If `N ^ 2 = 0`, some entry of `N` is a unit and `Φ * N = q • (N * Φ)`, then
`q * (tr Φ)² = (1 + q)² * det Φ`. Neither `q` nor `Φ` needs to be invertible. -/
theorem mul_trace_sq_eq_of_mul_eq_smul_mul_fin_two {R : Type*} [CommRing R]
    {Φ N : Matrix (Fin 2) (Fin 2) R} {q : R} {i j : Fin 2} (hN : N ^ 2 = 0) (hu : IsUnit (N i j))
    (hΦ : Φ * N = q • (N * Φ)) :
    q * Φ.trace ^ 2 = (1 + q) ^ 2 * Φ.det := by
  -- If a diagonal entry of `N` is a unit, then so are the off-diagonal ones.
  have h0 : N 0 1 * N 1 0 = -(N 0 0 * N 0 0) :=
    eq_neg_of_add_eq_zero_right (by simpa [sq, Matrix.mul_apply] using congrFun₂ hN 0 0)
  have h1 : N 0 1 * N 1 0 = -(N 1 1 * N 1 1) :=
    eq_neg_of_add_eq_zero_left (by simpa [sq, Matrix.mul_apply, mul_comm] using congrFun₂ hN 1 1)
  obtain ⟨l, hl⟩ : ∃ l, IsUnit (N l (l + 1)) := by
    fin_cases i <;> fin_cases j
    · exact ⟨0, isUnit_of_mul_isUnit_left (h0 ▸ (hu.mul hu).neg)⟩
    · exact ⟨0, hu⟩
    · exact ⟨1, hu⟩
    · exact ⟨0, isUnit_of_mul_isUnit_left (h1 ▸ (hu.mul hu).neg)⟩
  -- After a cyclic shift of the basis, the unit entry is the upper right one.
  let e : Fin 2 ≃ Fin 2 := Equiv.addLeft l
  obtain ⟨hP, _, δ, z, hF⟩ := exists_conj_eq_of_mul_eq_smul_mul_fin_two
    (Φ := Φ.submatrix e e) (N := N.submatrix e e) (q := q)
    (by rw [sq, submatrix_mul_equiv, ← sq, hN, submatrix_zero, Pi.zero_apply, Pi.zero_apply])
    (by simpa [e] using hl)
    (by rw [submatrix_mul_equiv, submatrix_mul_equiv, hΦ, submatrix_smul, Pi.smul_apply,
      Pi.smul_apply])
  have htr : Φ.trace = (Φ.submatrix e e).trace := by
    simpa only [reindex_apply, Equiv.symm_symm] using (trace_reindex_self e.symm Φ).symm
  rw [htr, ← det_submatrix_equiv_self e Φ, ← trace_conj' hP, ← det_conj' hP (Φ.submatrix e e), hF,
    trace_fin_two_of, det_fin_two_of]
  ring

section Coordinates

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The pairs `(N, Φ)` of `2 × 2` matrices with `N ^ 2 = 0`, `N 0 1` a unit and
`Φ * N = q • (N * Φ)`. -/
def intertwiningPairsFinTwo (q : R) : Set (Matrix (Fin 2) (Fin 2) R × Matrix (Fin 2) (Fin 2) R) :=
  {p | p.1 ^ 2 = 0 ∧ IsUnit (p.1 0 1) ∧ p.2 * p.1 = q • (p.1 * p.2)}

@[simp]
theorem mem_intertwiningPairsFinTwo_iff {q : R}
    {p : Matrix (Fin 2) (Fin 2) R × Matrix (Fin 2) (Fin 2) R} :
    p ∈ intertwiningPairsFinTwo q ↔
      p.1 ^ 2 = 0 ∧ IsUnit (p.1 0 1) ∧ p.2 * p.1 = q • (p.1 * p.2) :=
  Iff.rfl

/-- Ring homomorphisms preserve the pairs `(N, Φ)` with `N ^ 2 = 0`, `N 0 1` a unit and
`Φ * N = q • (N * Φ)`. -/
theorem map_mem_intertwiningPairsFinTwo (f : R →+* S) {q : R}
    {p : Matrix (Fin 2) (Fin 2) R × Matrix (Fin 2) (Fin 2) R}
    (hp : p ∈ intertwiningPairsFinTwo q) :
    (p.1.map f, p.2.map f) ∈ intertwiningPairsFinTwo (f q) := by
  obtain ⟨hN, hu, hΦ⟩ := hp
  refine ⟨?_, by simpa using hu.map f, ?_⟩
  · simpa [Matrix.map_pow] using congrArg (Matrix.map · f) hN
  · simpa [Matrix.map_mul, Matrix.map_smul'] using congrArg (Matrix.map · f) hΦ

/-- The matrix `N` with `N ^ 2 = 0` and top row `(a, b)`, together with the matrix `Φ` which in the
basis `(N e₂, e₂)` is `!![q * δ, z; 0, δ]`. -/
private theorem mk_mem_intertwiningPairsFinTwo (q a : R) (b : Rˣ) (δ z : R) :
    ((!![a, b; -(a ^ 2 * ↑b⁻¹), -a],
      !![q * δ + a * z, b * z; ↑b⁻¹ * (a * (1 - q) * δ - a ^ 2 * z), δ - a * z]) :
        Matrix (Fin 2) (Fin 2) R × Matrix (Fin 2) (Fin 2) R) ∈ intertwiningPairsFinTwo q := by
  have hb : (b : R) * ↑b⁻¹ = 1 := b.mul_inv
  refine ⟨?_, by simp, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [pow_two] <;> grind
  · ext i j
    fin_cases i <;> fin_cases j <;> simp <;> grind

/-- Every intertwining pair is one of the pairs of `mk_mem_intertwiningPairsFinTwo`. -/
private theorem exists_mk_eq_of_mem_intertwiningPairsFinTwo {q : R}
    {p : Matrix (Fin 2) (Fin 2) R × Matrix (Fin 2) (Fin 2) R}
    (hp : p ∈ intertwiningPairsFinTwo q) :
    ∃ x : R × Rˣ × R × R,
      (⟨_, mk_mem_intertwiningPairsFinTwo q x.1 x.2.1 x.2.2.1 x.2.2.2⟩ :
        intertwiningPairsFinTwo q) = ⟨p, hp⟩ := by
  obtain ⟨N, Φ⟩ := p
  obtain ⟨hN, ⟨b, hb⟩, hΦ⟩ := hp
  dsimp only at hN hb hΦ
  obtain ⟨hP, hNP, δ, z, hF⟩ := exists_conj_eq_of_mul_eq_smul_mul_fin_two hN ⟨b, hb⟩ hΦ
  have hΦP : Φ * !![N 0 1, 0; N 1 1, 1] = !![N 0 1, 0; N 1 1, 1] * !![q * δ, z; 0, δ] := by
    rw [← hF, Matrix.mul_assoc _ Φ,
      mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp hP)]
  -- The columns of these two identities express the entries of `N` and `Φ` through `b`, `δ`, `z`.
  rw [← Matrix.ext_iff] at hNP hΦP
  simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val',
    cons_val_zero, cons_val_one, cons_val_fin_one, ← hb] at hNP hΦP
  have hinv : (b : R) * ↑b⁻¹ = 1 := b.mul_inv
  refine ⟨(N 0 0, b, δ, z), Subtype.ext (Prod.ext ?_ ?_)⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [hb] <;> grind
  · ext i j
    fin_cases i <;> fin_cases j <;> simp <;> grind

/-- **Coordinates on intertwining pairs.** A pair `(N, Φ)` of `2 × 2` matrices with `N ^ 2 = 0`,
`N 0 1` a unit and `Φ * N = q • (N * Φ)` is determined by four free coordinates `(a, b, δ, z)`:
the top row `(a, b)` of `N`, with `b` a unit, and the entries `δ`, `z` of the matrix
`!![q * δ, z; 0, δ]` of `Φ` in the basis `(N e₂, e₂)`. -/
noncomputable def intertwiningPairsFinTwoEquiv (q : R) :
    intertwiningPairsFinTwo q ≃ R × Rˣ × R × R where
  toFun p := (p.val.1 0 0, p.property.2.1.unit,
    p.val.2 1 1 + p.val.1 0 0 * (↑p.property.2.1.unit⁻¹ * p.val.2 0 1),
    ↑p.property.2.1.unit⁻¹ * p.val.2 0 1)
  invFun x := ⟨_, mk_mem_intertwiningPairsFinTwo q x.1 x.2.1 x.2.2.1 x.2.2.2⟩
  left_inv := Function.RightInverse.leftInverse_of_surjective (fun x ↦ by ext <;> simp)
    fun p ↦ exists_mk_eq_of_mem_intertwiningPairsFinTwo p.property
  right_inv x := by
    ext <;> simp

variable {q : R}

@[simp]
theorem intertwiningPairsFinTwoEquiv_apply_fst (p : intertwiningPairsFinTwo q) :
    (intertwiningPairsFinTwoEquiv q p).1 = p.val.1 0 0 :=
  (rfl)

@[simp]
theorem coe_intertwiningPairsFinTwoEquiv_apply_snd_fst (p : intertwiningPairsFinTwo q) :
    ((intertwiningPairsFinTwoEquiv q p).2.1 : R) = p.val.1 0 1 :=
  (rfl)

/-- The coordinate `δ` in terms of the entries of `N` and `Φ`. Here `N 0 1` is a unit. -/
@[simp]
theorem intertwiningPairsFinTwoEquiv_apply_snd_snd_fst (p : intertwiningPairsFinTwo q) :
    (intertwiningPairsFinTwoEquiv q p).2.2.1 =
      p.val.2 1 1 + p.val.1 0 0 * (Ring.inverse (p.val.1 0 1) * p.val.2 0 1) := by
  simp [intertwiningPairsFinTwoEquiv, Ring.inverse_of_isUnit p.property.2.1]

/-- The last coordinate `z` is the upper right entry of `Φ` divided by that of `N`, which is a
unit. -/
@[simp]
theorem intertwiningPairsFinTwoEquiv_apply_snd_snd_snd (p : intertwiningPairsFinTwo q) :
    (intertwiningPairsFinTwoEquiv q p).2.2.2 = Ring.inverse (p.val.1 0 1) * p.val.2 0 1 := by
  simp [intertwiningPairsFinTwoEquiv, Ring.inverse_of_isUnit p.property.2.1]

/-- The pair with coordinates `(a, b, δ, z)`. -/
@[simp]
theorem coe_intertwiningPairsFinTwoEquiv_symm_apply (a : R) (b : Rˣ) (δ z : R) :
    ((intertwiningPairsFinTwoEquiv q).symm (a, b, δ, z) :
        Matrix (Fin 2) (Fin 2) R × Matrix (Fin 2) (Fin 2) R) =
      (!![a, b; -(a ^ 2 * ↑b⁻¹), -a],
        !![q * δ + a * z, b * z; ↑b⁻¹ * (a * (1 - q) * δ - a ^ 2 * z), δ - a * z]) :=
  (rfl)

/-- The determinant of `Φ` is `q * δ ^ 2`. -/
theorem det_snd_eq_mul_intertwiningPairsFinTwoEquiv_sq (p : intertwiningPairsFinTwo q) :
    p.val.2.det = q * (intertwiningPairsFinTwoEquiv q p).2.2.1 ^ 2 := by
  obtain ⟨⟨a, b, δ, z⟩, rfl⟩ := (intertwiningPairsFinTwoEquiv q).symm.surjective p
  have hb : (b : R) * ↑b⁻¹ = 1 := b.mul_inv
  rw [Equiv.apply_symm_apply, coe_intertwiningPairsFinTwoEquiv_symm_apply, det_fin_two_of]
  grind

/-- The matrix `1 + N` has determinant one. -/
theorem det_one_add_fst_of_intertwiningPairsFinTwo (p : intertwiningPairsFinTwo q) :
    (1 + p.val.1).det = 1 := by
  obtain ⟨⟨a, b, δ, z⟩, rfl⟩ := (intertwiningPairsFinTwoEquiv q).symm.surjective p
  have hb : (b : R) * ↑b⁻¹ = 1 := b.mul_inv
  have h : (1 : Matrix (Fin 2) (Fin 2) R) + !![a, b; -(a ^ 2 * ↑b⁻¹), -a] =
      !![1 + a, b; -(a ^ 2 * ↑b⁻¹), 1 - a] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg]
  rw [coe_intertwiningPairsFinTwoEquiv_symm_apply, h, det_fin_two_of]
  grind

/-- Ring homomorphisms act on the coordinates of an intertwining pair entrywise. -/
theorem intertwiningPairsFinTwoEquiv_map (f : R →+* S) (p : intertwiningPairsFinTwo q) :
    intertwiningPairsFinTwoEquiv (f q) ⟨_, map_mem_intertwiningPairsFinTwo f p.property⟩ =
      ((intertwiningPairsFinTwoEquiv q p).map f (Prod.map (Units.map f) (Prod.map f f))) := by
  obtain ⟨⟨a, b, δ, z⟩, rfl⟩ := (intertwiningPairsFinTwoEquiv q).symm.surjective p
  rw [Equiv.apply_symm_apply, ← Equiv.eq_symm_apply]
  refine Subtype.ext (Prod.ext ?_ ?_)
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp

end Coordinates

end Matrix
