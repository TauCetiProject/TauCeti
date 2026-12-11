/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Basic
public import TauCeti.Analysis.InnerProductSpace.Frame.Basic

/-!
# Resolutions of the identity by vectors over a field with complex embeddings

Fix a finite family of complex embeddings `φ τ : E →+* ℂ`, for instance the embeddings of a
CM type indexed by the infinite places. A vector `u : n → E` is read as the complex vector
`(φ τ (u c))_{(τ, c)}` (`TauCeti.embeddingVector`), and the inner product with it is the linear
form `u†z = ∑_{(τ, c)} conj (φ τ (u c)) z_{(τ, c)}` (`TauCeti.inner_embeddingVector_left`).

A family `u j` with multiplicities `m j` is a *resolution of the identity*
(`TauCeti.IsResolutionOfIdentity`) if `z = ∑ j, m j (u j† z) u j` for all `z`, that is, if the
frame operator of the family in which each `u j` is taken `m j` times is the identity: it is a
Parseval frame. This is equivalent to the coordinate identity
`∑ j, m j φ σ (u j c) conj (φ τ (u j c')) = δ`, which only involves finitely many complex
numbers and can therefore be transported along any ring homomorphism out of `ℂ`, such as an
embedding of `ℂ` into `ℂ_[p]`.

## Main declarations

* `TauCeti.embeddingVector`: a vector over `E` read through the embeddings.
* `TauCeti.IsResolutionOfIdentity`: resolutions of the identity with multiplicities.
* `TauCeti.isResolutionOfIdentity_iff_sum_mul`: the coordinate characterization.
* `TauCeti.IsResolutionOfIdentity.sum_mul_conj_inner`: Parseval's identity
  `∑ j, m j conj (u j† z') (u j† z) = ∑ x, conj (z' x) z x`.
* `TauCeti.IsResolutionOfIdentity.sum_map_mul`: the coordinate identity transported along a ring
  homomorphism `ι : ℂ →+* R`.
* `TauCeti.IsResolutionOfIdentity.sum_mul_linearForm`: with the forms read through `ι`,
  `∑ j, m j ν j (u j† z) = z_x`, where `ν j = ι (φ τ (u j c))` for `x = (τ, c)`.
* `TauCeti.isResolutionOfIdentity_single_div`: a tight frame of length `b ^ 2` in `E`, scaled by
  `1 / (b k)` and placed in each coordinate of `Eⁿ` with multiplicity `k ^ 2`, is a resolution of
  the identity.

## Provenance

These are `New.dagger`, `New.IsResolution`, `New.IsResolution.sum_conj_mul` and
`New.IsResolution.sum_smul_linearSeries` in `grh/src/New/Derivatives/FormalGroup/Resolution.lean`,
and the scaling step of `New.IsTightFrame.isResolution` in
`grh/src/New/Derivatives/Vacuum/StandardDataProducts.lean`, of lsernau/grh-lean at revision
`72fead1`. Here the resolution property is stated through `TauCeti.frameOperator`.
-/

public section

open scoped InnerProductSpace ComplexConjugate

namespace TauCeti

variable {E T n J : Type*} [Fintype T] [Fintype n] [Fintype J]

section CommRing

variable [CommRing E]

/-- The vector `u : n → E` read as the complex vector with coordinates `φ τ (u c)` at
`(τ, c)`, through the family of complex embeddings `φ`. -/
noncomputable def embeddingVector (φ : T → E →+* ℂ) (u : n → E) : EuclideanSpace ℂ (T × n) :=
  WithLp.toLp 2 fun x ↦ φ x.1 (u x.2)

omit [Fintype T] [Fintype n] [Fintype J] in
@[simp]
theorem embeddingVector_apply (φ : T → E →+* ℂ) (u : n → E) (x : T × n) :
    embeddingVector φ u x = φ x.1 (u x.2) :=
  (rfl)

omit [Fintype J] in
/-- The inner product with `embeddingVector φ u` is the linear form
`u†z = ∑_{(τ, c)} conj (φ τ (u c)) z_{(τ, c)}`. -/
theorem inner_embeddingVector_left (φ : T → E →+* ℂ) (u : n → E) (z : EuclideanSpace ℂ (T × n)) :
    ⟪embeddingVector φ u, z⟫_ℂ = ∑ x, conj (φ x.1 (u x.2)) * z x := by
  simp [PiLp.inner_apply, mul_comm]

/-- The vectors `u j`, read through the embeddings `φ` and taken `m j` times, form a
*resolution of the identity*: `z = ∑ j, m j (u j† z) u j` for every complex vector `z`, that is,
the frame operator of the repeated family is the identity. -/
def IsResolutionOfIdentity (φ : T → E →+* ℂ) (u : J → n → E) (m : J → ℕ) : Prop :=
  frameOperator ℂ (fun i : Σ j, Fin (m j) ↦ embeddingVector φ (u i.fst)) = LinearMap.id

/-- A family is a resolution of the identity exactly when
`∑ j, m j φ σ (u j c) conj (φ τ (u j c')) = δ_{(σ, c), (τ, c')}`. -/
theorem isResolutionOfIdentity_iff_sum_mul [DecidableEq T] [DecidableEq n]
    {φ : T → E →+* ℂ} {u : J → n → E} {m : J → ℕ} :
    IsResolutionOfIdentity φ u m ↔ ∀ x y : T × n,
      ∑ j, (m j : ℂ) * (φ x.1 (u j x.2) * conj (φ y.1 (u j y.2))) = if x = y then 1 else 0 := by
  let A : Matrix (T × n) (Σ j, Fin (m j)) ℂ := Matrix.of fun x i ↦ φ x.1 (u i.fst x.2)
  have hA := Matrix.toEuclideanLin_mul_conjTranspose_eq_frameOperator A
  rw [IsResolutionOfIdentity, ← show (fun i ↦ WithLp.toLp 2 (A.col i)) =
    fun i : Σ j, Fin (m j) ↦ embeddingVector φ (u i.fst) from rfl, ← hA,
    ← Matrix.toLpLin_one, (Matrix.toEuclideanLin (𝕜 := ℂ)).injective.eq_iff, ← Matrix.ext_iff]
  refine forall₂_congr fun x y ↦ ?_
  simp [A, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sigma]

namespace IsResolutionOfIdentity

variable {φ : T → E →+* ℂ} {u : J → n → E} {m : J → ℕ}

/-- **Parseval's identity.** For a resolution of the identity,
`∑ j, m j conj (u j† z') (u j† z) = ∑ x, conj (z' x) z x`. -/
theorem sum_mul_conj_inner (hu : IsResolutionOfIdentity φ u m) (z z' : EuclideanSpace ℂ (T × n)) :
    ∑ j, (m j : ℂ) *
        (conj ⟪embeddingVector φ (u j), z'⟫_ℂ * ⟪embeddingVector φ (u j), z⟫_ℂ) =
      ∑ x, conj (z' x) * z x := by
  have h := inner_frameOperator_left (𝕜 := ℂ) (fun i : Σ j, Fin (m j) ↦
    embeddingVector φ (u i.fst)) z' z
  rw [hu] at h
  simp only [LinearMap.id_apply, PiLp.inner_apply, analysisMap_apply, RCLike.inner_apply,
    Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  simpa [PiLp.inner_apply, mul_comm] using h.symm

/-- For a resolution of the identity, the coordinate identity holds after any ring homomorphism
`ι` out of `ℂ`: `∑ j, m j ι (φ σ (u j c)) ι (conj (φ τ (u j c'))) = δ`. -/
theorem sum_map_mul [DecidableEq T] [DecidableEq n] (hu : IsResolutionOfIdentity φ u m)
    {R : Type*} [CommRing R] (ι : ℂ →+* R) (x y : T × n) :
    ∑ j, (m j : R) * ι (φ x.1 (u j x.2)) * ι (conj (φ y.1 (u j y.2))) =
      if x = y then 1 else 0 := by
  have h := congrArg ι (isResolutionOfIdentity_iff_sum_mul.mp hu x y)
  simpa [map_sum, apply_ite ι, mul_assoc] using h

/-- For a resolution of the identity and `x = (τ, c)`, with the forms read through a ring
homomorphism `ι` out of `ℂ`: `∑ j, m j ν j (u j† z) = z_x`, where `ν j = ι (φ τ (u j c))` and
`u j† z = ∑ y, ι (conj (φ y.1 (u j y.2))) z_y`, as power series over the codomain of `ι`. -/
theorem sum_mul_linearForm (hu : IsResolutionOfIdentity φ u m)
    {R : Type*} [CommRing R] (ι : ℂ →+* R) (x : T × n) :
    ∑ j, (m j : MvPowerSeries (T × n) R) * MvPowerSeries.C (ι (φ x.1 (u j x.2))) *
        ∑ y, MvPowerSeries.C (ι (conj (φ y.1 (u j y.2)))) * MvPowerSeries.X y =
      MvPowerSeries.X x := by
  classical
  simp only [Finset.mul_sum, ← mul_assoc, ← map_natCast (MvPowerSeries.C (σ := T × n) (R := R)),
    ← map_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← map_sum, hu.sum_map_mul, apply_ite MvPowerSeries.C, map_one,
    map_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end IsResolutionOfIdentity

end CommRing

/-- A tight frame `w` of length `b ^ 2` in `E`, that is
`∑ i, φ σ (w i) conj (φ τ (w i)) = b ^ 2 δ_{σ τ}`, gives a resolution of the identity of `Eⁿ`:
the vectors `w i / (b k)` placed in each coordinate, taken `k ^ 2` times each, for `b, k ≠ 0`. -/
theorem isResolutionOfIdentity_single_div [Field E] [DecidableEq T] [DecidableEq n] {I : Type*}
    [Fintype I] {φ : T → E →+* ℂ} {w : I → E} {b k : ℕ} (hb : b ≠ 0) (hk : k ≠ 0)
    (hw : ∀ σ τ, ∑ i, φ σ (w i) * conj (φ τ (w i)) = if σ = τ then (b : ℂ) ^ 2 else 0) :
    IsResolutionOfIdentity φ (fun p : I × n ↦ Pi.single p.2 (w p.1 / (b * k)))
      (fun _ ↦ k ^ 2) := by
  rw [isResolutionOfIdentity_iff_sum_mul]
  rintro ⟨σ, c⟩ ⟨τ, c'⟩
  rw [Fintype.sum_prod_type_right, Finset.sum_eq_single c
    (fun d _ hd ↦ by simp [Pi.single_apply, Ne.symm hd]) (by simp)]
  by_cases hc : c = c'
  · subst hc
    have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    have hsum : ∑ i, ((k ^ 2 : ℕ) : ℂ) * (φ σ ((Pi.single c (w i / (b * k)) : n → E) c) *
        conj (φ τ ((Pi.single c (w i / (b * k)) : n → E) c))) =
        ((k : ℂ) / (b * k)) ^ 2 * ∑ i, φ σ (w i) * conj (φ τ (w i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.single_eq_same, map_div₀, map_mul, map_natCast]
      field_simp [hb', hk']
      push_cast
      ring
    rw [hsum, hw]
    simp only [Prod.mk.injEq, and_true]
    split_ifs
    · field_simp [hb', hk']
    · simp
  · simp [Ne.symm hc, hc]

end TauCeti
