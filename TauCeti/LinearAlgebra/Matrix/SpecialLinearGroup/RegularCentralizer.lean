/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
public import TauCeti.LinearAlgebra.Matrix.Commute

/-!
# The centralizer of a regular `2 × 2` matrix

For a `2 × 2` matrix `g` with determinant `1` and invertible discriminant `tr(g)² - 4`, the
centralizer of `g` in `M₂(R)` is its `R`-span of `1` and `g`: a matrix `X` commutes with `g`
exactly when `X = α • 1 + β • g` for some scalars `α, β : R`. The invertibility of `tr(g)² - 4`
is exactly regularity of the characteristic polynomial; it does not require `R` to be a field or
`2` to be invertible.

For `g ∈ SL₂(R)` the affine combination has determinant
`det (α • 1 + β • g) = α² + α β tr(g) + β²`, and the centralizer is commutative. These are the
centralizer facts used in `SurfaceGroupCharacterVarieties` §0.8, where the commutator trace of
`α • 1 + β • g` is computed; here they are proved rather than cited.

## Main results

* `TauCeti.det_scalar_add_smul_of_det_eq_one`: `det (α • 1 + β • g) = α² + α β tr(g) + β²` for
  `det g = 1`.
* `TauCeti.commute_iff_exists_scalar_add_smul_of_isUnit_discr`: the centralizer of a regular
  `g` with `det g = 1` is `{α • 1 + β • g}`.
* `TauCeti.commute_of_commute_of_isUnit_discr`: the centralizer of such a `g` is commutative.
-/

public section

noncomputable section

open Matrix

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- For a `2 × 2` matrix `g` of determinant `1`, the affine combination `α • 1 + β • g` has
determinant `α² + α β tr(g) + β²`. -/
theorem det_scalar_add_smul_of_det_eq_one (g : Matrix (Fin 2) (Fin 2) R) (hg : g.det = 1)
    (α β : R) :
    (α • (1 : Matrix (Fin 2) (Fin 2) R) + β • g).det =
      α ^ 2 + α * β * g.trace + β ^ 2 := by
  have h := TauCeti.Matrix.det_smul_sub_smul_one_fin_two g β (-α)
  rw [show β • g - (-α) • (1 : Matrix (Fin 2) (Fin 2) R) =
      α • (1 : Matrix (Fin 2) (Fin 2) R) + β • g by
    rw [neg_smul, sub_neg_eq_add, add_comm]] at h
  rw [h, hg]
  ring

/-- **The centralizer of a regular `2 × 2` matrix of determinant one.** Let `g` have determinant
`1` and invertible discriminant `tr(g)² - 4`. Then a matrix `X` commutes with `g` exactly when it
is an affine combination `α • 1 + β • g`. -/
theorem commute_iff_exists_scalar_add_smul_of_isUnit_discr
    (g : Matrix (Fin 2) (Fin 2) R) (hg : g.det = 1) (h : IsUnit (g.trace ^ 2 - 4))
    (X : Matrix (Fin 2) (Fin 2) R) :
    Commute X g ↔ ∃ α β : R, X = α • 1 + β • g := by
  classical
  constructor
  · intro hX
    set p : R := g 0 0
    set q : R := g 0 1
    set r : R := g 1 0
    set s : R := g 1 1
    set a : R := X 0 0
    set b : R := X 0 1
    set c : R := X 1 0
    set d : R := X 1 1
    have hdet : p * s - q * r = 1 := by
      have := hg
      rw [Matrix.det_fin_two] at this
      simpa only [p, q, r, s] using this
    have hval : (p - s) ^ 2 + 4 * q * r = g.trace ^ 2 - 4 := by
      have htr : g.trace = p + s := by
        rw [Matrix.trace_fin_two]
      rw [htr]
      linear_combination -4 * hdet
    have hunit : IsUnit ((p - s) ^ 2 + 4 * q * r) := by
      rw [hval]
      exact h
    let u := hunit.unit
    let uinv : R := ↑(u⁻¹ : Rˣ)
    have hu : (u : R) = (p - s) ^ 2 + 4 * q * r := by
      simpa only [u] using hunit.unit_spec
    have hu_mul_inv : (u : R) * uinv = 1 := by
      simpa only [uinv] using Units.mul_inv u
    have hu_inv_mul : uinv * (u : R) = 1 := by
      simpa only [uinv] using Units.inv_mul u
    have hcomm := (TauCeti.commute_fin_two_iff_entries (M := X) (N := g)).mp hX
    have h1 : b * r = q * c := by
      simpa only [a, b, c, p, q, r, s] using hcomm.1
    have h2 : b * (p - s) = q * (a - d) := by
      simpa only [a, b, c, d, p, q, r, s] using hcomm.2.1
    have h3 : c * (p - s) = r * (a - d) := by
      simpa only [a, b, c, d, p, q, r, s] using hcomm.2.2
    let num : R := (a - d) * (p - s) + 2 * (b * r + c * q)
    let β : R := num * uinv
    have cancel : ∀ t : R, t * (u : R) = 0 → t = 0 := by
      intro t ht
      have h' := congrArg (fun z : R => z * uinv) ht
      simpa only [zero_mul, mul_assoc, hu_mul_inv, mul_one] using h'
    have hnum : (β * q) * (u : R) = q * num := by
      dsimp only [β]
      rw [show num * uinv * q * (u : R) = q * num * (uinv * (u : R)) by ring]
      rw [hu_inv_mul, mul_one]
    have hb_num : b * ((p - s) ^ 2 + 4 * q * r) = q * num := by
      dsimp only [num]
      linear_combination (p - s) * h2 + 2 * q * h1
    have hb : b = β * q := by
      apply sub_eq_zero.mp
      apply cancel
      rw [sub_mul, hnum, hu, hb_num, sub_self]
    have hc_num : c * ((p - s) ^ 2 + 4 * q * r) = r * num := by
      dsimp only [num]
      linear_combination (p - s) * h3 - 2 * r * h1
    have hc : c = β * r := by
      apply sub_eq_zero.mp
      apply cancel
      have hrnum : (β * r) * (u : R) = r * num := by
        dsimp only [β]
        rw [show num * uinv * r * (u : R) = r * num * (uinv * (u : R)) by ring]
        rw [hu_inv_mul, mul_one]
      rw [sub_mul, hrnum, hu, hc_num, sub_self]
    have hd_num : (a - d) * ((p - s) ^ 2 + 4 * q * r) = num * (p - s) := by
      dsimp only [num]
      linear_combination -2 * r * h2 - 2 * q * h3
    have hd : a - d = β * (p - s) := by
      apply sub_eq_zero.mp
      apply cancel
      have hβd_u : (β * (p - s)) * (u : R) = num * (p - s) := by
        dsimp only [β]
        rw [show num * uinv * (p - s) * (u : R) =
            num * (p - s) * (uinv * (u : R)) by ring]
        rw [hu_inv_mul, mul_one]
      rw [sub_mul, hβd_u, hu, hd_num, sub_self]
    refine ⟨a - β * p, β, ?_⟩
    have hd' : d = a - β * (p - s) := by linear_combination -hd
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.add_apply, Matrix.smul_apply, p, q, r, s, a, b, c, d,
        hb, hc, hd']
    ring
  · rintro ⟨α, β, rfl⟩
    exact (Commute.one_left g).smul_left α |>.add_left ((Commute.refl g).smul_left β)

/-- The centralizer of a regular `2 × 2` matrix of determinant one is commutative: two matrices
commuting with `g` commute with each other. -/
theorem commute_of_commute_of_isUnit_discr (g X Y : Matrix (Fin 2) (Fin 2) R)
    (hg : g.det = 1) (h : IsUnit (g.trace ^ 2 - 4))
    (hX : Commute X g) (hY : Commute Y g) : Commute X Y := by
  obtain ⟨α, β, rfl⟩ :=
    (commute_iff_exists_scalar_add_smul_of_isUnit_discr g hg h X).mp hX
  obtain ⟨γ, δ, rfl⟩ :=
    (commute_iff_exists_scalar_add_smul_of_isUnit_discr g hg h Y).mp hY
  have hL : Commute (α • (1 : Matrix (Fin 2) (Fin 2) R)) (γ • 1 + δ • g) :=
    (Commute.one_left _).smul_left α
  have hg1 : Commute g (γ • (1 : Matrix (Fin 2) (Fin 2) R)) :=
    (Commute.one_right g).smul_right γ
  have hgg : Commute g (δ • g) := (Commute.refl g).smul_right δ
  have hgY : Commute g (γ • 1 + δ • g) := hg1.add_right hgg
  exact hL.add_left (hgY.smul_left β)

end TauCeti
