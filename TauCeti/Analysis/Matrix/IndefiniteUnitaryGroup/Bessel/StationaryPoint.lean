/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.StandardPosition
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.StationaryPosition
public import TauCeti.RepresentationTheory.DiscreteSeries.LowestKType.Steep

/-!
# A point of bounded Bessel length at a stationary position

Let `J₁ = splitGram ϱ (middleGram 1)` be the split form on `ℂ ^ (BesselIndex ϱ κ)`, of rank
`r = k + 2 ϱ + 1` with `k = #κ`, and let `p` be a unitary matrix with `pᴴ J₁ p = diag ε`. Split
the coordinates as `X ⊕ Fin (2 ϱ + 2)` and those of `κ` as `X ⊕ Fin 1`, with signs `ε = 1` on `X`
and alternating `+1, -1, …` on `Fin (2 ϱ + 2)`. For real weights `w` on the coordinates of `J₁` and
`w'` on `κ` that agree on `X`, with `w` strictly decreasing in `[-3 B, -B]` off `X`, separated by at
least `1` there, and `w' ∈ [0, B']` at the last coordinate of `κ`, where `1 ≤ B`, there are
a stationary position `(v, i₀)` for the diagonal weights and a point
`x` of the unitary group of `J₁` that carries `(p v, p i₀)` to the standard frame and inclusion,
with Bessel length `ℓ(x) ≤ b ^ (5 (ϱ + 1))` as soon as `3 B + B' ≤ b ²` and `8 (ϱ + 1) r ≤ b`
(`TauCeti.exists_isStationaryPosition_and_besselLength_le`).

For a steep discrete series parameter `l` and a parameter `u` of `U(κ)` whose lowest `K`-type is
`a` at the last coordinate and `0` on `X`, the weights are the lowest `K`-types
(`TauCeti.DiscreteSeries.IsSteep.exists_isStationaryPosition_and_besselLength_le`). This is the
point at which the Bessel period of the discrete series coefficient of `l` is to be bounded below:
the group of the position in `U(diag ε)` is `(x p)⁻¹ H (x p)` for the Bessel group `H`
(`TauCeti.mem_positionGroup_iff_exists_frameEquiv_mul_eq`).

## Main results

* `TauCeti.exists_isStationaryPosition_and_besselLength_le`: the position and the point, for real
  weights.
* `TauCeti.DiscreteSeries.IsSteep.exists_isStationaryPosition_and_besselLength_le`: the same for
  the lowest `K`-types of a steep parameter and of a parameter of `U(κ)`.

## References

* Adapted from `New.DiscreteSeries.IsSteep.exists_stationary_point_with_frame` and
  `New.DiscreteSeries.mul_sqrt_mul_pow_le_pow` in `src/New/Spanning/Bessel/LargeFunction.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
  descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the
  frame `p` is an instance and the weights are those of discrete series parameters; here the frame
  is an argument and the first theorem takes any real weights.
-/

public section

open Matrix

namespace TauCeti

variable {ϱ : ℕ} {κ X : Type*} [Fintype κ] [DecidableEq κ]

/-- The bound `(4 ϱ + 4) √r (3 B + B') ^ (2 ϱ + 2) ≤ b ^ (5 (ϱ + 1))` when `3 B + B' ≤ b ^ 2` and
`8 (ϱ + 1) r ≤ b`. -/
private lemma mul_sqrt_mul_pow_le_pow {r B B' b : ℝ} (hr : 1 ≤ r) (hB : 1 ≤ B) (hB' : 0 ≤ B')
    (hb : 3 * B + B' ≤ b ^ 2) (hbr : 8 * (ϱ + 1) * r ≤ b) :
    (4 * (ϱ : ℝ) + 4) * (√r * (3 * B + B') ^ (2 * ϱ + 2)) ≤ b ^ (5 * (ϱ + 1)) := by
  have hb1 : 1 ≤ b := by nlinarith
  have hsqrt : √r ≤ r := Real.sqrt_le_iff.mpr ⟨by positivity, le_self_pow₀ hr two_ne_zero⟩
  have hMb : (3 * B + B') ^ (2 * ϱ + 2) ≤ b ^ (4 * (ϱ + 1)) := by
    rw [show 4 * (ϱ + 1) = 2 * (2 * ϱ + 2) by ring, pow_mul]
    exact pow_le_pow_left₀ (by linarith) hb _
  calc (4 * (ϱ : ℝ) + 4) * (√r * (3 * B + B') ^ (2 * ϱ + 2))
      ≤ (8 * (ϱ + 1) * r) * b ^ (4 * (ϱ + 1)) := by
        rw [mul_assoc (8 * ((ϱ : ℝ) + 1))]
        gcongr
        linarith
    _ ≤ b * b ^ (4 * (ϱ + 1)) := by gcongr
    _ ≤ b ^ (5 * (ϱ + 1)) := by
        rw [← pow_succ']
        exact pow_le_pow_right₀ hb1 (by omega)

/-- **A point of bounded Bessel length at a stationary position.** Let `p` be unitary with
`pᴴ J₁ p = diag ε`, for the split form `J₁ = splitGram ϱ (middleGram 1)` of rank `r`. Split the
coordinates as `e : X ⊕ Fin (2 ϱ + 2) ≃ BesselIndex ϱ κ` and `τ : X ⊕ Fin 1 ≃ κ`, with `ε = 1` on
`X` and alternating signs `+, -, …` on `Fin (2 ϱ + 2)`. Let the real weights `w` and `w'` agree on
`X`, let `w` decrease strictly on `Fin (2 ϱ + 2)` with values in `[-3 B, -B]` that differ pairwise
by at least `1`, and let `w'` lie in `[0, B']` at the last coordinate of `κ`, where `1 ≤ B` and
`0 ≤ B'`. If `3 B + B' ≤ b ^ 2` and `8 (ϱ + 1) r ≤ b`, there are a stationary position `(v, i₀)`
of `U(κ)` in `U(diag ε)` for the diagonal weights, with `i₀` the identity on `X`, and a point `x`
of `U(J₁)` carrying `p v` to the standard frame and `p i₀` to the standard inclusion, of Bessel
length at most `b ^ (5 (ϱ + 1))`. -/
theorem exists_isStationaryPosition_and_besselLength_le
    {e : X ⊕ Fin (2 * ϱ + 2) ≃ BesselIndex ϱ κ} {τ : X ⊕ Fin 1 ≃ κ}
    {ε : BesselIndex ϱ κ → ℂ} {w : BesselIndex ϱ κ → ℝ} {w' : κ → ℝ} {B B' b : ℝ}
    (p : unitaryGroup (BesselIndex ϱ κ) ℂ)
    (hp : (p : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)ᴴ *
      splitGram ϱ (middleGram (κ := κ) (1 : ℂ)) * p = diagonal ε)
    (hεX : ∀ x, ε (e (.inl x)) = 1) (hε : ∀ i : Fin (2 * ϱ + 2), ε (e (.inr i)) = (-1) ^ (i : ℕ))
    (hwX : ∀ x, w (e (.inl x)) = w' (τ (.inl x))) (hw : StrictAnti fun i ↦ w (e (.inr i)))
    (hwI : ∀ i, w (e (.inr i)) ∈ Set.Icc (-3 * B) (-B))
    (hwg : Pairwise fun i i' : Fin (2 * ϱ + 2) ↦ 1 ≤ |w (e (.inr i)) - w (e (.inr i'))|)
    (hw' : w' (τ (.inr 0)) ∈ Set.Icc 0 B') (hB : 1 ≤ B) (hB' : 0 ≤ B')
    (hb : 3 * B + B' ≤ b ^ 2) (hbr : 8 * (ϱ + 1) * Fintype.card (BesselIndex ϱ κ) ≤ b) :
    ∃ (v : Matrix (BesselIndex ϱ κ) (Fin (ϱ + 1)) ℂ) (i₀ : Matrix (BesselIndex ϱ κ) κ ℂ)
      (x : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))),
      IsStationaryPosition (diagonal ε) 1 (diagonal fun k ↦ (w k : ℂ))
          (diagonal fun k ↦ (w' k : ℂ)) (fun x ↦ e (.inl x)) (fun x ↦ τ (.inl x)) ϱ v i₀ ∧
        ((x : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *
            (p : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) * i₀ = besselInclusionMatrix ∧
        ((x : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *
            (p : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) * v = besselFrameMatrix ∧
        besselLength ((splitGramGrading κ ϱ (1 : ℂ)).unitaryGroupEquiv x) ≤
          b ^ (5 * (ϱ + 1)) := by
  classical
  -- The stationary position with `ϱ + 1` vectors, for `L = 2 ϱ + 2 = 1 + 2 ϱ + 1`.
  obtain ⟨v, i₀, hP, hlast, -, -, hnorm⟩ :=
    exists_isStationaryPosition_and_norm_le (d := ϱ) (L' := 1) (e := e) (e' := τ) (ε := ε)
      (η := fun _ ↦ 1) (w := w) (w' := w') (B := B) (B' := B') (by omega)
      (fun x ↦ by rw [hεX]) (fun _ ↦ one_ne_zero) hε
      (fun j ↦ by rw [Fin.eq_zero j]; simp) hwX hw (Subsingleton.strictMono _) hB hB' hwI
      (fun j ↦ by rwa [Fin.eq_zero j]) hwg (fun j j' h ↦ (h (Subsingleton.elim j j')).elim)
  rw [diagonal_one] at hP
  have hεne (k : BesselIndex ϱ κ) : ε k ≠ 0 := by
    obtain ⟨y, rfl⟩ := e.surjective k
    rcases y with y | i
    · simp [hεX]
    · simp [hε]
  have hJu : IsUnit (diagonal ε).det := by
    rw [det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ hεne k
  -- The diagonal real weight is self-adjoint for the diagonal form.
  have hμ : formAdjoint (diagonal ε) (diagonal ε) (diagonal fun k ↦ (w k : ℂ)) =
      diagonal fun k ↦ (w k : ℂ) := by
    rw [formAdjoint_eq_iff hJu, diagonal_conjTranspose, diagonal_mul_diagonal,
      diagonal_mul_diagonal]
    congr 1
    funext k
    simp [mul_comm]
  have hpair (a b : ℕ) (hab : a + b ≤ 2 * ϱ) :=
    hP.star_dotProduct_pow_mulVec hJu hμ hab
  rw [hlast] at hpair
  obtain ⟨x, hxi, hxv, hlen⟩ :=
    hP.toIsUnitaryPosition.exists_mul_mul_eq_besselFrameMatrix_and_besselLength_le p hp
    (M := (3 * B + B') ^ (2 * ϱ + 2)) (w := fun c ↦ (diagonal fun k ↦ (w k : ℂ)) ^ c *ᵥ v.col 0)
    (fun a ↦ hP.pow_mulVec_col_zero a) (fun c hc k ↦ hnorm c hc k)
    (fun a b _ hab ↦ by rw [hpair a b hab.le]; simp [hab.ne])
    (fun a b _ hab ↦ by rw [hpair a b hab.le]; simp [hab])
  refine ⟨v, i₀, x, hP, hxi, hxv, hlen.trans ?_⟩
  exact mul_sqrt_mul_pow_le_pow (by exact_mod_cast Fintype.card_pos) hB hB' hb hbr

namespace DiscreteSeries

/-- **The point of a steep parameter.** Let `l` be steep for the signs `ε` with bound `B ≥ 1` and
the splitting `e : X ⊕ Fin (2 ϱ + 2) ≃ BesselIndex ϱ κ`, and let the lowest `K`-type of the
parameter `u` of `U(κ)` be `a` at `τ (.inr 0)` and `0` on `X`, for `τ : X ⊕ Fin 1 ≃ κ`. Let `p` be
unitary with `pᴴ J₁ p = diag ε` for the split form `J₁` of rank `r`. If `3 B + a ≤ b ^ 2` and
`8 (ϱ + 1) r ≤ b`, there are a stationary position `(v, i₀)` for the lowest `K`-types of `l` and
`u` and a point `x` carrying `p v` and `p i₀` to the standard frame and inclusion, of Bessel length
at most `b ^ (5 (ϱ + 1))`. -/
theorem IsSteep.exists_isStationaryPosition_and_besselLength_le
    {ε : BesselIndex ϱ κ → ℤˣ} {l : BesselIndex ϱ κ → ℤ} {u : κ → ℤ} {B b : ℝ} {a : ℕ}
    {e : X ⊕ Fin (2 * ϱ + 2) ≃ BesselIndex ϱ κ} (hl : IsSteep ε l B e) (τ : X ⊕ Fin 1 ≃ κ)
    (hu : ∀ i, lowestKType (1 : κ → ℤˣ) u i = if i = τ (.inr 0) then (a : ℤ) else 0)
    (p : unitaryGroup (BesselIndex ϱ κ) ℂ)
    (hp : (p : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)ᴴ *
      splitGram ϱ (middleGram (κ := κ) (1 : ℂ)) * p = diagonal fun k ↦ ((ε k : ℤ) : ℂ))
    (hB : 1 ≤ B) (hb : 3 * B + a ≤ b ^ 2)
    (hbr : 8 * (ϱ + 1) * Fintype.card (BesselIndex ϱ κ) ≤ b) :
    ∃ (v : Matrix (BesselIndex ϱ κ) (Fin (ϱ + 1)) ℂ) (i₀ : Matrix (BesselIndex ϱ κ) κ ℂ)
      (x : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))),
      IsStationaryPosition (diagonal fun k ↦ ((ε k : ℤ) : ℂ)) 1
          (diagonal fun k ↦ (lowestKType ε l k : ℂ))
          (diagonal fun k ↦ (lowestKType (1 : κ → ℤˣ) u k : ℂ)) (fun x ↦ e (.inl x))
          (fun x ↦ τ (.inl x)) ϱ v i₀ ∧
        ((x : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *
            (p : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) * i₀ = besselInclusionMatrix ∧
        ((x : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *
            (p : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) * v = besselFrameMatrix ∧
        besselLength ((splitGramGrading κ ϱ (1 : ℂ)).unitaryGroupEquiv x) ≤
          b ^ (5 * (ϱ + 1)) := by
  have h := TauCeti.exists_isStationaryPosition_and_besselLength_le (e := e) (τ := τ)
    (w := fun k ↦ (lowestKType ε l k : ℝ)) (w' := fun k ↦ (lowestKType (1 : κ → ℤˣ) u k : ℝ))
    (B' := a) p hp (fun x ↦ by simp [hl.sign_inl x]) (fun i ↦ by simp [hl.sign_inr i])
    (fun x ↦ by simp [hl.weight_inl x, hu])
    (fun i j hij ↦ by
      have := hl.strictAnti_weight_inr hij
      simp only at this ⊢
      exact_mod_cast this) hl.weight_inr_mem_Icc
    (fun i i' hii' ↦ by
      have h : lowestKType ε l (e (.inr i)) ≠ lowestKType ε l (e (.inr i')) :=
        hl.strictAnti_weight_inr.injective.ne hii'
      have h' : (1 : ℤ) ≤ |lowestKType ε l (e (.inr i)) - lowestKType ε l (e (.inr i'))| :=
        Int.one_le_abs (sub_ne_zero.mpr h)
      exact_mod_cast h')
    (by simp [hu]) hB (Nat.cast_nonneg a) hb hbr
  simpa only [Complex.ofReal_intCast] using h

end DiscreteSeries

end TauCeti
