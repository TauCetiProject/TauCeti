/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.CentralPhase
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.CuspFrame
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Unipotent.Covering

/-!
# Short cusp frames with covered unipotent radical

Below a bound for the lengths of a short lattice basis, a framed Hermitian space has a cusp: a
nonzero matrix `X` of lattice vectors with `X* J X = 0`, with a complementary matrix `Y` of
lattice vectors, such that every point `u` of the adelic unipotent radical of `x⁻¹ X` is moved by a
rational point `γ` of that radical into the set of points within `δ` of `1` at the infinite places
with finite part in the principal level `K(M)`: `γ * u` lies in that set.

## Main definitions

* `FramedHermitianSpace.adelicFrameInvMul`: the adelic matrix `x⁻¹ X` of a matrix `X` over `E`,
  where `x` is the adelic frame of the space; `FramedHermitianSpace.prodEquiv_adelicFrameInvMul`
  identifies its two parts with `FramedHermitianSpace.rationalFrameCoords`.

## Main results

* `FramedHermitianSpace.exists_forall_mem_adelicUnipotentRadical_exists_mul_mem_levelBox`: the
  statement above, from `FramedHermitianSpace.exists_short_isotropic_matrix` and
  `FramedHermitianSpace.exists_mem_rationalPoints_mul_mem_levelBox`.

## Attribution

Adapted from `New.Space.exists_cuspFrame` in `src/Lib/Adelic/AutomorphicForms/Cuspidality.lean`
of leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0, descended from
https://github.com/lsernau/grh-lean), where the bound is stated for the first minimum and the
cusp is packaged as a `New.Space.CuspFrame`.
-/

public section

open IsDedekindDomain Matrix Module NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ} (V : FramedHermitianSpace E s) {p : Type*}

/-- The adelic matrix `x⁻¹ X` of a matrix `X` over `E`, where `x = (x_∞, x_f)` is the adelic frame
of `V`: the frame coordinates `V.rationalFrameCoords X = (x_∞⁻¹ X, x_f⁻¹ X)` assembled into one
adelic matrix. -/
noncomputable def adelicFrameInvMul (X : Matrix ι p E) : Matrix ι p 𝔸[E] :=
  (Matrix.prodEquiv ι p (InfiniteAdeleRing E) 𝔸ᶠ[E]).symm (V.rationalFrameCoords X)

/-- Splitting `V.adelicFrameInvMul X` into its infinite and finite parts gives the frame
coordinates `V.rationalFrameCoords X`. -/
theorem prodEquiv_adelicFrameInvMul (X : Matrix ι p E) :
    Matrix.prodEquiv ι p (InfiniteAdeleRing E) 𝔸ᶠ[E] (V.adelicFrameInvMul X) =
      V.rationalFrameCoords X :=
  Equiv.apply_symm_apply _ _

/-- The infinite part of `V.adelicFrameInvMul X` is `x_∞⁻¹ X`. -/
@[simp]
theorem map_fst_adelicFrameInvMul (X : Matrix ι p E) :
    (V.adelicFrameInvMul X).map Prod.fst = (↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *
      X.map (algebraMap E (InfiniteAdeleRing E)) := by
  rw [coe_units_inv, ← rationalFrameCoords_fst, ← V.prodEquiv_adelicFrameInvMul X,
    Matrix.prodEquiv_apply]

/-- The finite part of `V.adelicFrameInvMul X` is `x_f⁻¹ X`. -/
@[simp]
theorem map_snd_adelicFrameInvMul (X : Matrix ι p E) :
    (V.adelicFrameInvMul X).map Prod.snd =
      (↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]) * X.map (algebraMap E 𝔸ᶠ[E]) := by
  rw [coe_units_inv, ← rationalFrameCoords_snd, ← V.prodEquiv_adelicFrameInvMul X,
    Matrix.prodEquiv_apply]

/-- **Cusps with covered radical.** Let `b` be a rational lattice basis of `ι → E`, of size
`n + 2 = |ι|`, ordered by length `ℓ`, `N` a positive integer in the different of `E`, `M ≠ 0` and
`0 ≤ δ ≤ 1`, and let `c = 6 (n + 2)³ [E : ℚ]² N M`. If
`(ℓ (b 0) * ∏ j, ℓ (b j)) ^ 2 < (δ / c) ^ (n + 3)`, there are a nonzero matrix `X` of lattice
vectors with `X* J X = 0` and a matrix `Y` of lattice vectors with `X* J Y = 0` and
`Y e + f X* J = 1` for some `e`, `f`, whose columns have lengths at most `r ≤ R` with
`c r R ≤ δ`, such that every `u` in the adelic unipotent radical of `x⁻¹ X` is moved by a rational
point `γ` of that radical into the box: `γ * u` is within `δ` of `1` at every infinite place, with
finite part in `K(M)`. -/
theorem exists_forall_mem_adelicUnipotentRadical_exists_mul_mem_levelBox {n : ℕ}
    (b : Basis (Fin (n + 2)) E (ι → E)) (hb : ∀ i, b i ∈ V.lattice)
    (hs : Monotone (V.vectorLength ∘ b)) {N : ℕ} (hN : N ≠ 0)
    (hNd : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) {M : ℕ} (hM : M ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδ₁ : δ ≤ 1)
    (hsmall : (V.vectorLength (b 0) * ∏ j, V.vectorLength (b j)) ^ 2 <
      (δ / (6 * Fintype.card ι ^ 3 * finrank ℚ E ^ 2 * N * M)) ^ (n + 3)) :
    ∃ (X Y : Matrix ι ι E) (r R : ℝ), X ≠ 0 ∧ Xᴴ * V.gram * X = 0 ∧ Xᴴ * V.gram * Y = 0 ∧
      (∃ e f : Matrix ι ι E, Y * e + f * (Xᴴ * V.gram) = 1) ∧
      (∀ j, X.col j ∈ V.lattice) ∧ (∀ j, Y.col j ∈ V.lattice) ∧
      (∀ j, V.vectorLength (X.col j) ≤ r) ∧ (∀ j, V.vectorLength (Y.col j) ≤ R) ∧ r ≤ R ∧
      6 * Fintype.card ι ^ 3 * finrank ℚ E ^ 2 * N * M * (r * R) ≤ δ ∧
      ∀ u ∈ adelicUnipotentRadical s (V.adelicFrameInvMul X),
        ∃ γ ∈ V.rationalPoints ⊓ adelicUnipotentRadical s (V.adelicFrameInvMul X),
          γ * u ∈ adelicUnitaryGroup.levelBox s δ
            (principalUnitaryLevel E ι (Ideal.span {(M : 𝓞 E)})) := by
  set c : ℝ := 6 * Fintype.card ι ^ 3 * finrank ℚ E ^ 2 * N * M
  obtain ⟨i₀, -⟩ := Function.ne_iff.1 (b.ne_zero 0)
  have : Nonempty ι := ⟨i₀⟩
  have hc : 1 ≤ c := by
    have h1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 Fintype.card_pos
    have h2 : (1 : ℝ) ≤ finrank ℚ E := Nat.one_le_cast.2 Module.finrank_pos
    have h3 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hN)
    have h4 : (1 : ℝ) ≤ M := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hM)
    calc (1 : ℝ) ≤ 6 * 1 ^ 3 * 1 ^ 2 * 1 * 1 := by norm_num
      _ ≤ c := by simp only [c]; gcongr
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  obtain ⟨X, Y, e, f, r, R, hX0, hX, hXY, h_split, hXL, hYL, hXr, hYR, hrR, hrRδ⟩ :=
    V.exists_short_isotropic_matrix b hb hs (div_nonneg hδ hc0.le)
      ((div_le_self hδ hc).trans hδ₁) hsmall
  have hcrR : c * (r * R) ≤ δ := ((lt_div_iff₀' hc0).1 hrRδ).le
  refine ⟨X, Y, r, R, hX0, hX, hXY, ⟨e, f, h_split⟩, hXL, hYL, hXr, hYR, hrR, hcrR,
    fun u hu ↦ ?_⟩
  rw [Matrix.mul_assoc] at hX hXY
  exact V.exists_mem_rationalPoints_mul_mem_levelBox hN hNd hM hX hXY h_split hXL hYL hrR hXr hYR
    hδ₁ hcrR (V.map_fst_adelicFrameInvMul X) (V.map_snd_adelicFrameInvMul X) hu

end TauCeti.FramedHermitianSpace
