/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.BlaschkeProduct
public import TauCeti.Analysis.Complex.Pick.Interpolation
import TauCeti.Analysis.Complex.Pick.Blaschke
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

/-!
# The singular case of Pick's theorem

Let `z i` be finitely many distinct points of the open unit disc and let `f` be a Schur function
with `f (z i) = w i`. If the Pick matrix `((1 - w i * conj (w j)) / (1 - z i * conj (z j)))` is not
positive definite, then `f` is a finite Blaschke product on the disc, and its degree is the rank of
the matrix. Conversely, for a finite Blaschke product of degree `n` and `N` distinct points, the
Pick matrix of its values has rank `min N n`, so it is positive definite exactly when `N ≤ n`.

## Main statements

* `TauCeti.isFiniteBlaschkeProduct_rank_pickMatrix`: for distinct points and a Pick matrix that is
  not positive definite, every Schur interpolant is a finite Blaschke product whose degree is the
  rank of the matrix.
* `TauCeti.IsFiniteBlaschkeProduct.posDef_pickMatrix_iff`,
  `TauCeti.IsFiniteBlaschkeProduct.rank_pickMatrix`: positive definiteness and rank of the Pick
  matrix of the values of a finite Blaschke product at distinct points.

## Implementation notes

The proof is the Schur algorithm, by induction on the number of points. After a disc automorphism
one of the points is `0`. If `‖f 0‖ = 1`, then `f` is constant and the Pick matrix is `0`.
Otherwise the Schur step of `f` interpolates at the remaining points, and passing to it lowers by
one both the rank of the Pick matrix and, for a finite Blaschke product, the degree.

## References

* D. Sarason, *Generalized interpolation in H∞*, Trans. Amer. Math. Soc. 127 (1967), 179–203,
  §5, Corollary, p. 189: in the singular case the interpolant is a rational function of constant
  modulus on the unit circle with fewer zeros than there are points. The proof there uses operators
  on Hardy space; the Schur algorithm used here also gives the degree.
-/

public section

open Metric Set Matrix ComplexConjugate Function
open scoped ComplexOrder

namespace TauCeti

variable {ι : Type*}

/-! ### Interpolation by finite Blaschke products -/

/-- The alternative proved by induction on the points `z i`. Either the Pick matrix of the values of
`f` is not positive definite, and `f` is a finite Blaschke product whose degree is the rank of the
matrix and less than the number of points; or the matrix is positive definite, and `f` is not a
finite Blaschke product of degree less than the number of points. -/
private def RankAlternative {α : Type*} (z : α → ℂ) (f : ℂ → ℂ) : Prop :=
  (¬(pickMatrix z (f ∘ z)).PosDef ∧
      ∃ n < Nat.card α, IsFiniteBlaschkeProduct f n ∧ (pickMatrix z (f ∘ z)).rank = n) ∨
    ((pickMatrix z (f ∘ z)).PosDef ∧ ∀ n, IsFiniteBlaschkeProduct f n → Nat.card α ≤ n)

/-- The alternative for `f` follows from the one for `f ∘ φ_{-a}` at the points `φ_a (z i)`. -/
private lemma rankAlternative_of_moebius {α : Type*} {a : ℂ} (ha : ‖a‖ < 1) {z : α → ℂ}
    (hz : ∀ i, ‖z i‖ < 1) {f : ℂ → ℂ}
    (h : RankAlternative (fun i ↦ blaschkeFactor a (z i)) fun ξ ↦ f (blaschkeFactor (-a) ξ)) :
    RankAlternative z f := by
  have hd (i : α) := one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (hz i).le ha
  have hw : (fun ξ ↦ f (blaschkeFactor (-a) ξ)) ∘ (fun i ↦ blaschkeFactor a (z i)) = f ∘ z :=
    funext fun i ↦ congrArg f (blaschkeFactor_neg_apply_blaschkeFactor ha (hz i).le)
  rw [RankAlternative, hw] at h
  simpa only [RankAlternative, blaschkeFactor_of_norm_lt_one ha,
    isFiniteBlaschkeProduct_comp_blaschkeFactor_iff (γ := -a) (by rwa [norm_neg]),
    posDef_pickMatrix_moebius_left_iff ha hz,
    rank_pickMatrix_moebius_left (one_sub_sq_norm_pos_of_norm_lt_one ha).ne' hd] using h

/-- The inductive step, with the new point at `0`: the alternative for `f` follows from the one for
its Schur step at the other points. -/
private lemma rankAlternative_option {α : Type*} [Finite α] {z : Option α → ℂ} (hinj : Injective z)
    (hz : ∀ i, ‖z i‖ < 1) (hz₀ : z none = 0) {f : ℂ → ℂ} (hf : IsSchurFunction f)
    (IH : RankAlternative (z ∘ some) (schurStep f)) : RankAlternative z f := by
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self one_pos
  rcases (hf.norm_apply_le_one h0).lt_or_eq with hb | hb
  · have hne (j : α) : z (some j) ≠ 0 := fun h ↦ Option.some_ne_none j (hinj (h.trans hz₀.symm))
    have hw (i : Option α) : ‖(f ∘ z) i‖ ≤ 1 := hf.norm_apply_le_one (mem_ball_zero_iff.mpr (hz i))
    have hd (i j : α) : 1 - z (some i) * conj (z (some j)) ≠ 0 := by
      rw [mul_comm]
      exact one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (hz _).le (hz _)
    -- Move the values by `φ_{f 0}`; divided by the points they are the values of the Schur step.
    let ω : Option α → ℂ := fun i ↦ ((f ∘ z) i - f 0) / (1 - conj (f 0) * (f ∘ z) i)
    have hω₀ : ω none = 0 := by simp [ω, hz₀]
    have hω : (fun j ↦ ω (some j) / z (some j)) = schurStep f ∘ z ∘ some :=
      funext fun j ↦ by simp only [ω, Function.comp_apply, schurStep_apply_of_ne (hne j)]
    have hrank := rank_pickMatrix_option_zero hz₀ hω₀ hne hd
    have hpos := posDef_pickMatrix_option_zero_iff hz₀ hω₀ hne fun j ↦ hz _
    rw [rank_pickMatrix_moebius_right (one_sub_sq_norm_pos_of_norm_lt_one hb).ne' z fun i ↦
      one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (hw i) hb, hω] at hrank
    rw [posDef_pickMatrix_moebius_right_iff hb hw, hω] at hpos
    rw [RankAlternative, Finite.card_option, hrank, hpos]
    refine IH.imp (fun ⟨hP, n, hn, hB, hr⟩ ↦ ⟨hP, n + 1, Nat.succ_lt_succ hn, ?_, by rw [hr]⟩)
      fun ⟨hP, hdeg⟩ ↦ ⟨hP, fun n hB ↦ ?_⟩
    · exact (hB.schurUnstep hb).congr (eqOn_schurUnstep_schurStep hf.mapsTo hb)
    · cases n with
      | zero =>
        obtain ⟨c, hc, hfc⟩ := isFiniteBlaschkeProduct_zero_iff.mp hB
        exact absurd (hfc h0 ▸ hc) hb.ne
      | succ n => exact Nat.succ_le_succ (hdeg n hB.schurStep)
  · -- A Schur function with `‖f 0‖ = 1` is constant, and its Pick matrix vanishes.
    have hc := hf.eqOn_const_of_norm_apply_zero_eq_one hb
    have hfz : f ∘ z = const _ (f 0) := funext fun i ↦ hc (mem_ball_zero_iff.mpr (hz i))
    have hP : pickMatrix z (f ∘ z) = 0 := by
      ext i j
      simp [hfz, one_sub_mul_conj_eq_ofReal (f 0), hb]
    rw [RankAlternative, hP]
    exact Or.inl ⟨fun h ↦ (h.diag_pos (i := none)).ne' (Matrix.zero_apply _ _), 0, Nat.card_pos,
      isFiniteBlaschkeProduct_zero_iff.mpr ⟨f 0, hb, hc⟩, rank_zero⟩

/-- The alternative holds for every Schur function and every finite family of distinct points of the
open unit disc. -/
private lemma rankAlternative_of_finite (α : Type*) [Finite α] : ∀ z : α → ℂ, Injective z →
    (∀ i, ‖z i‖ < 1) → ∀ f, IsSchurFunction f → RankAlternative z f := by
  induction α using Finite.induction_empty_option with
  | of_equiv e h =>
    intro z hinj hz f hf
    have := h _ (hinj.comp e.injective) (fun i ↦ hz _) f hf
    rwa [RankAlternative, ← comp_assoc, ← pickMatrix_submatrix, rank_submatrix,
      posDef_submatrix_equiv, Nat.card_congr e] at this
  | h_empty => exact fun _ _ _ _ _ ↦ Or.inr ⟨PosDef.of_isEmpty _, fun n _ ↦ by simp⟩
  | @h_option α _ IH =>
    intro z hinj hz f hf
    have ha := hz none
    have ha' : ‖-z none‖ < 1 := by rwa [norm_neg]
    have hz' (i : Option α) : ‖blaschkeFactor (z none) (z i)‖ < 1 :=
      norm_blaschkeFactor_lt_one ha (hz i)
    have hinj' : Injective fun i ↦ blaschkeFactor (z none) (z i) := fun i j h ↦ hinj <| by
      simpa only [blaschkeFactor_neg_apply_blaschkeFactor ha (hz _).le] using
        congrArg (blaschkeFactor (-z none)) h
    have hg : IsSchurFunction fun ξ ↦ f (blaschkeFactor (-z none) ξ) :=
      hf.comp ((analyticOnNhd_blaschkeFactor _).differentiableOn.mono ball_subset_closedBall)
        fun ξ hξ ↦ mem_ball_zero_iff.mpr
          (norm_blaschkeFactor_lt_one ha' (mem_ball_zero_iff.mp hξ))
    exact rankAlternative_of_moebius ha hz (rankAlternative_option hinj' hz'
      ((blaschkeFactor_eq_zero_iff ha.le).mpr ⟨ha, rfl⟩) hg
      (IH _ (hinj'.comp (Option.some_injective α)) (fun _ ↦ hz' _) _ hg.schurStep))

/-- **The singular case of Pick's theorem.** Let `z i` be finitely many distinct points of the open
unit disc and `w i` complex numbers whose Pick matrix `pickMatrix z w` is not positive definite.
Then every Schur function taking the value `w i` at `z i` for every `i` is a finite Blaschke product
on the open unit disc, and its degree is the rank of `pickMatrix z w`. -/
theorem isFiniteBlaschkeProduct_rank_pickMatrix [Finite ι] {z w : ι → ℂ} (hz : ∀ i, ‖z i‖ < 1)
    (hinj : Injective z) (hP : ¬(pickMatrix z w).PosDef) {f : ℂ → ℂ} (hf : IsSchurFunction f)
    (hfw : ∀ i, f (z i) = w i) : IsFiniteBlaschkeProduct f (pickMatrix z w).rank := by
  obtain rfl : f ∘ z = w := funext hfw
  obtain ⟨-, n, -, hB, hr⟩ | ⟨h, -⟩ := rankAlternative_of_finite ι z hinj hz f hf
  · rwa [hr]
  · exact absurd h hP

namespace IsFiniteBlaschkeProduct

variable {f : ℂ → ℂ} {n : ℕ}

/-- For finitely many distinct points `z i` of the open unit disc, the Pick matrix of the values of
a finite Blaschke product of degree `n` is positive definite if and only if there are at most `n`
points. -/
theorem posDef_pickMatrix_iff [Finite ι] (hf : IsFiniteBlaschkeProduct f n) {z : ι → ℂ}
    (hz : ∀ i, ‖z i‖ < 1) (hinj : Injective z) :
    (pickMatrix z (f ∘ z)).PosDef ↔ Nat.card ι ≤ n := by
  obtain ⟨hP, m, hm, hB, -⟩ | ⟨hP, hdeg⟩ :=
    rankAlternative_of_finite ι z hinj hz f hf.isSchurFunction
  · exact iff_of_false hP (hB.unique hf ▸ hm).not_ge
  · exact iff_of_true hP (hdeg n hf)

/-- For finitely many distinct points `z i` of the open unit disc, the Pick matrix of the values of
a finite Blaschke product of degree `n` has rank the minimum of the number of points and `n`. -/
theorem rank_pickMatrix [Finite ι] (hf : IsFiniteBlaschkeProduct f n) {z : ι → ℂ}
    (hz : ∀ i, ‖z i‖ < 1) (hinj : Injective z) :
    (pickMatrix z (f ∘ z)).rank = min (Nat.card ι) n := by
  obtain ⟨-, m, hm, hB, hr⟩ | ⟨hP, hdeg⟩ :=
    rankAlternative_of_finite ι z hinj hz f hf.isSchurFunction
  · obtain rfl := hB.unique hf
    rw [hr, min_eq_right hm.le]
  · have := Fintype.ofFinite ι
    classical
    rw [rank_of_isUnit _ hP.isUnit, ← Nat.card_eq_fintype_card, min_eq_left (hdeg n hf)]

end IsFiniteBlaschkeProduct

/-! ### Examples -/

/-- For the points `0, 1 / 2` and the values `0, 1 / 2` the Pick matrix has rank `1`; the
interpolant is the identity. -/
example : (pickMatrix ![0, 1 / 2] ![0, 1 / 2]).rank = 1 := by
  have hid : IsFiniteBlaschkeProduct id 1 :=
    (isFiniteBlaschkeProduct_blaschkeFactor (a := 0) (by simp)).congr fun z _ ↦ by simp
  have h := hid.rank_pickMatrix (z := ![0, 1 / 2]) (by norm_num [Fin.forall_fin_two])
    (by simp [Injective, Fin.forall_fin_two])
  simpa using h

/-- The points must be distinct: for the point `0` taken twice with the value `0`, the Pick matrix
is not positive definite, and the zero function interpolates but is not a finite Blaschke product
of any degree. -/
example : ¬(pickMatrix ![0, 0] ![0, 0]).PosDef ∧ IsSchurFunction (fun _ ↦ 0) ∧
    ∀ n, ¬IsFiniteBlaschkeProduct (fun _ ↦ 0) n := by
  refine ⟨fun h ↦ h.det_pos.ne' (by simp [det_fin_two]), IsSchurFunction.const (by simp),
    fun n h ↦ ?_⟩
  -- Multiplying the zero function by `z` would raise its degree by one.
  have h' := (h.mul (isFiniteBlaschkeProduct_blaschkeFactor (a := 0) (by simp))).congr
    (g := fun _ ↦ 0) fun z _ ↦ by simp
  exact n.succ_ne_self (h'.unique h)

end TauCeti
