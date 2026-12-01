/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.SkewAdjoint
public import TauCeti.Geometry.Symplectic.Hamiltonian.Hyperbolic
public import TauCeti.Geometry.Symplectic.SymplecticTransport
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Geometry.Symplectic.Plane
import TauCeti.LinearAlgebra.End.Basic

/-!
# Williamson normal forms on a symplectic plane

Let `(V, ω)` be a real symplectic vector space and `A` an endomorphism of `V`. A *normal pair*
for `A` is a pair `(q, p)` with `ω(q, p) = 1` on which `A` takes one of the three standard forms
of the elements of `sp(2, ℝ)`:

* **elliptic**, `A q = -c p` and `A p = c q` with `c ≠ 0`, so `A² = -c²`;
* **hyperbolic**, `A q = a q` and `A p = -a p` with `a ≠ 0`, so `A² = a²`;
* **parabolic**, `A q = 0` and `A p = ε q` with `ε ≠ 0`, so `A² = 0`.

In the coordinates `v = x q + y p`, the quadratic Hamiltonian `v ↦ ω(A v, v) / 2` of `A` (see
`TauCeti.SymplecticForm.hamiltonianEnd`) is `c (x² + y²) / 2`, `a x y` and `ε y² / 2`
respectively. These are the elliptic and hyperbolic blocks of Williamson's normal forms of
quadratic Hamiltonians, and the nilpotent block of a degenerate one. Williamson's classification
of the Cartan subalgebras of `sp(V, ω)`, which describes the nondegenerate rank-zero points of
integrable systems (`TauCeti.SymplecticForm.IsNondegenerateQuadraticFamily`), assembles such
blocks, together with four-dimensional focus-focus blocks, into a Darboux basis.

This file constructs normal pairs.

* An elliptic pair through a vector `v` exists as soon as `A² v = -c² v` and `c ω(A v, v) > 0`
  (`TauCeti.SymplecticForm.exists_apply_eq_one_apply_eq_neg_smul_apply_eq_smul`); the vector `q`
  is a positive multiple of `v`. The sign of `c` is the sign of the Hamiltonian, which is definite
  on the plane spanned by the pair.
* A parabolic pair through `v` exists as soon as `A² v = 0` and `ε ω(A v, v) > 0`
  (`TauCeti.SymplecticForm.exists_apply_eq_one_apply_eq_zero_apply_eq_smul`); the vector `p` is a
  positive multiple of `v`. Any `ε` of the right sign occurs, since rescaling `(q, p)` to
  `(t q, t⁻¹ p)` changes `ε` to `t⁻² ε`.
* For `A` in the symplectic Lie algebra `sp(V, ω)` with `A² = a²`, `a ≠ 0`, every eigenvector `q`
  for `a` has a partner `p` in the eigenspace for `-a` with `ω(q, p) = 1`
  (`TauCeti.SymplecticForm.exists_apply_eq_one_apply_eq_neg_smul`), and on a nonzero space such an
  eigenvector exists, giving a hyperbolic pair
  (`TauCeti.SymplecticForm.exists_apply_eq_one_apply_eq_smul_apply_eq_neg_smul`).

None of these needs `V` to be two-dimensional. On a plane, where a pair with `ω(q, p) = 1` is a
basis, every element of `sp(V, ω)` has a normal pair or vanishes, and normal pairs classify
`sp(V, ω)` up to linear symplectomorphism. The square of `A ∈ sp(V, ω)` is a homothety `κ`
(`TauCeti.SymplecticForm.exists_mul_self_eq_smul_one`), and two elements `A`, `B` of the
symplectic Lie algebras of two symplectic planes are conjugate by a linear symplectomorphism
exactly when they have the same `κ` and their Hamiltonians `v ↦ ω(A v, v)` take positive values
together and negative values together
(`TauCeti.SymplecticForm.exists_isSymplectomorphism_forall_apply_eq_iff`). Thus the nonzero orbits
are the hyperbolic ones (`κ > 0`, one for each `κ`), the elliptic ones (`κ < 0`, two for each
`κ`, told apart by the sign of the Hamiltonian) and the two parabolic ones (`κ = 0`).

In terms of quadratic forms rather than endomorphisms, a quadratic form `Q` on a symplectic plane
that takes both a negative and a positive value is `ν x y` with `ν > 0` in the dual coordinates of
some Darboux basis (`TauCeti.SymplecticForm.exists_isDarbouxBasis_eq_smul_hyperbolic`). After
making the two given vectors `u`, `w` orthogonal for `Q`, the vectors `√(Q w) u ± √(-Q u) w` are
null for `Q`, and a rescaling of them is a Darboux basis in which `Q` is a multiple of the
hyperbolic block (`TauCeti.SymplecticForm.eq_polar_smul_hyperbolic_of_apply_eq_zero`).

## Main results

* `TauCeti.SymplecticForm.exists_apply_eq_one_apply_eq_neg_smul_apply_eq_smul`: elliptic pairs.
* `TauCeti.SymplecticForm.exists_apply_eq_one_apply_eq_zero_apply_eq_smul`: parabolic pairs.
* `TauCeti.SymplecticForm.exists_apply_eq_one_apply_eq_smul_apply_eq_neg_smul`: hyperbolic pairs.
* `exists_apply_eq_one_apply_eq_neg_smul_apply_eq_smul_of_neg_of_mul_self_eq_smul_one`:
  elliptic pairs on a plane for `A² = κ`, `κ < 0`.
* `TauCeti.SymplecticForm.exists_isSymplectomorphism_forall_apply_eq_iff`: the classification of
  the symplectic Lie algebra of a plane up to linear symplectomorphism.
* `TauCeti.SymplecticForm.exists_isDarbouxBasis_eq_smul_hyperbolic`: an indefinite quadratic form
  on a symplectic plane is a positive multiple of the hyperbolic block of a Darboux basis.

## References

* J. Williamson, *On the algebraic problem concerning the normal forms of linear dynamical
  systems*, American Journal of Mathematics 58 (1936), 141–163.
* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Appendix 6.
* A. V. Bolsinov and A. T. Fomenko, *Integrable Hamiltonian Systems: Geometry, Topology,
  Classification*, Chapman & Hall/CRC, 2004, Section 1.8.
-/

public section

noncomputable section

open Module

namespace TauCeti.SymplecticForm

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  {ω : SymplecticForm V} {ω' : SymplecticForm W}

/-! ### Normal pairs -/

/-- **Elliptic normal pairs.** If `A² v = -c² v` and `c ω(A v, v) > 0`, then a positive multiple
`q` of `v` and the vector `p = -c⁻¹ A q` satisfy `ω(q, p) = 1`, `A q = -c p` and `A p = c q`. On
the plane they span, the Hamiltonian `ω(A ·, ·) / 2` of `A` is `c (x² + y²) / 2`. -/
theorem exists_apply_eq_one_apply_eq_neg_smul_apply_eq_smul {A : Module.End ℝ V} {v : V} {c : ℝ}
    (hAv : A (A v) = -(c ^ 2) • v) (hv : 0 < c * ω (A v) v) :
    ∃ q p : V, ω q p = 1 ∧ A q = -c • p ∧ A p = c • q ∧ ∃ μ : ℝ, 0 < μ ∧ q = μ • v := by
  set x := ω (A v) v
  have hc : c ≠ 0 := by rintro rfl; simp at hv
  obtain ⟨μ, hμ0, hμ⟩ := Real.exists_pos_sq_mul_eq_of_mul_pos hv
  refine ⟨μ • v, -(c⁻¹ * μ) • A v, ?_, ?_, ?_, μ, hμ0, rfl⟩
  · have hvAv : ω v (A v) = -x := by rw [← ω.neg_eq]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hvAv]
    field_simp
    linear_combination hμ
  · rw [map_smul, smul_smul]
    congr 1
    field_simp
  · rw [map_smul, hAv, smul_smul, smul_smul]
    congr 1
    field_simp

/-- **Parabolic normal pairs.** If `A² v = 0` and `ε ω(A v, v) > 0`, then a positive multiple `p`
of `v` and the vector `q = ε⁻¹ A p` satisfy `ω(q, p) = 1`, `A q = 0` and `A p = ε q`. On the
plane they span, the Hamiltonian `ω(A ·, ·) / 2` of `A` is `ε y² / 2`. -/
theorem exists_apply_eq_one_apply_eq_zero_apply_eq_smul {A : Module.End ℝ V} {v : V} {ε : ℝ}
    (hAv : A (A v) = 0) (hv : 0 < ε * ω (A v) v) :
    ∃ q p : V, ω q p = 1 ∧ A q = 0 ∧ A p = ε • q ∧ ∃ μ : ℝ, 0 < μ ∧ p = μ • v := by
  have hε : ε ≠ 0 := by rintro rfl; simp at hv
  obtain ⟨μ, hμ0, hμ⟩ := Real.exists_pos_sq_mul_eq_of_mul_pos hv
  refine ⟨(ε⁻¹ * μ) • A v, μ • v, ?_, ?_, ?_, μ, hμ0, rfl⟩
  · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    field_simp
    linear_combination hμ
  · rw [map_smul, hAv, smul_zero]
  · rw [map_smul, smul_smul]
    congr 1
    field_simp

/-- **Hyperbolic partners.** Let `A ∈ sp(V, ω)` satisfy `A² = a²` with `a ≠ 0`. Every nonzero
eigenvector `q` of `A` for `a` has a partner `p`, an eigenvector for `-a`, with `ω(q, p) = 1`. -/
theorem exists_apply_eq_one_apply_eq_neg_smul {A : Module.End ℝ V}
    (hA : A ∈ skewAdjointLieSubalgebra ω.toBilinForm) {a : ℝ} (ha : a ≠ 0)
    (hAA : A * A = a ^ 2 • 1) {q : V} (hq : q ≠ 0) (hAq : A q = a • q) :
    ∃ p : V, ω q p = 1 ∧ A p = -a • p := by
  obtain ⟨y, hy⟩ := ω.exists_apply_eq_one hq
  have hAy : ω.toBilinForm q (A y) = -a := by
    have h := (LinearMap.mem_skewAdjointSubmodule A).1 hA q y
    simp only [hAq, map_smul, LinearMap.smul_apply, hy, smul_eq_mul, mul_one, Pi.neg_apply,
      map_neg] at h
    linarith
  have hAAy : A (A y) = a ^ 2 • y := by
    simpa using LinearMap.congr_fun hAA y
  refine ⟨(2 * a)⁻¹ • (a • y - A y), ?_, ?_⟩
  · simp only [map_smul, map_sub, smul_eq_mul, hy, hAy]
    field_simp
    ring
  · rw [map_smul, map_sub, map_smul, hAAy]
    module

/-- **Hyperbolic normal pairs.** On a nonzero space, an element `A ∈ sp(V, ω)` with `A² = a²`,
`a ≠ 0`, has a pair `(q, p)` with `ω(q, p) = 1`, `A q = a q` and `A p = -a p`. On the plane they
span, the Hamiltonian `ω(A ·, ·) / 2` of `A` is `a x y`. -/
theorem exists_apply_eq_one_apply_eq_smul_apply_eq_neg_smul [Nontrivial V] {A : Module.End ℝ V}
    (hA : A ∈ skewAdjointLieSubalgebra ω.toBilinForm) {a : ℝ} (ha : a ≠ 0)
    (hAA : A * A = a ^ 2 • 1) :
    ∃ q p : V, ω q p = 1 ∧ A q = a • q ∧ A p = -a • p := by
  -- The homothety `-a` is not in `sp(V, ω)`, so `A + a` is nonzero, and its image consists of
  -- eigenvectors for `a`.
  have hne : A + a • 1 ≠ 0 := by
    intro h
    have hA' : (-a) • (1 : Module.End ℝ V) = A := by
      rw [neg_smul, eq_neg_of_add_eq_zero_left h]
    exact ha (neg_eq_zero.1 (eq_zero_of_smul_one_mem (ω := ω) (hA' ▸ hA)))
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 hne
  set q := A v + a • v
  have hq : q ≠ 0 := by simpa [q] using hv
  have hAq : A q = a • q := by
    have hAAv : A (A v) = a ^ 2 • v := by simpa using LinearMap.congr_fun hAA v
    rw [map_add, map_smul, hAAv, smul_add, smul_smul, sq, add_comm]
  obtain ⟨p, hqp, hAp⟩ := exists_apply_eq_one_apply_eq_neg_smul hA ha hAA hq hAq
  exact ⟨q, p, hqp, hAq, hAp⟩

/-! ### Symplectic planes -/

section Plane

/-- **Elliptic normal pairs on a plane.** On a symplectic plane, an endomorphism `A` with
`A² = κ`, `κ < 0`, has a pair `(q, p)` with `ω(q, p) = 1`, `A q = -c p` and `A p = c q` for some
`c` with `c² = -κ`. -/
theorem exists_apply_eq_one_apply_eq_neg_smul_apply_eq_smul_of_neg_of_mul_self_eq_smul_one
    (hV : finrank ℝ V = 2) {A : Module.End ℝ V} {κ : ℝ} (hκ : κ < 0) (hAA : A * A = κ • 1) :
    ∃ c : ℝ, c ^ 2 = -κ ∧ ∃ q p : V, ω q p = 1 ∧ A q = -c • p ∧ A p = c • q := by
  -- Take `c = ±√(-κ)` with the sign of `ω(A v, v)` for some `v ≠ 0`.
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨v, hv0⟩ := exists_ne (0 : V)
  have hv := apply_ne_zero_of_neg_of_mul_self_eq_smul_one (ω := ω) hV hκ hAA hv0
  have hsqrt : 0 < √(-κ) := Real.sqrt_pos.2 (neg_pos.2 hκ)
  have hsqrt2 : √(-κ) ^ 2 = -κ := Real.sq_sqrt (neg_nonneg.2 hκ.le)
  obtain ⟨c, hsq, hc⟩ : ∃ c : ℝ, c ^ 2 = -κ ∧ 0 < c * ω (A v) v := by
    rcases lt_or_gt_of_ne hv with h | h
    · exact ⟨-√(-κ), by rw [neg_sq, hsqrt2], by nlinarith⟩
    · exact ⟨√(-κ), hsqrt2, by positivity⟩
  have hAAv : A (A v) = -(c ^ 2) • v := by
    simpa [hsq] using LinearMap.congr_fun hAA v
  obtain ⟨q, p, hqp, hAq, hAp, -⟩ := exists_apply_eq_one_apply_eq_neg_smul_apply_eq_smul hAAv hc
  exact ⟨c, hsq, q, p, hqp, hAq, hAp⟩

/-- **Williamson's classification on a symplectic plane.** Two elements `A` and `B` of the
symplectic Lie algebras of symplectic planes `(V, ω)` and `(W, ω')` are conjugate by a linear
symplectomorphism exactly when their squares are the same homothety and their Hamiltonians
`v ↦ ω(A v, v)` and `w ↦ ω'(B w, w)` take positive values together and negative values
together. -/
theorem exists_isSymplectomorphism_forall_apply_eq_iff (hV : finrank ℝ V = 2)
    (hW : finrank ℝ W = 2) {A : Module.End ℝ V} {B : Module.End ℝ W}
    (hA : A ∈ skewAdjointLieSubalgebra ω.toBilinForm)
    (hB : B ∈ skewAdjointLieSubalgebra ω'.toBilinForm) :
    (∃ e : V ≃ₗ[ℝ] W, IsSymplectomorphism ω ω' e ∧ ∀ v, e (A v) = B (e v)) ↔
      (∀ κ : ℝ, A * A = κ • 1 ↔ B * B = κ • 1) ∧
      ((∃ v, 0 < ω (A v) v) ↔ ∃ w, 0 < ω' (B w) w) ∧
      ((∃ v, ω (A v) v < 0) ↔ ∃ w, ω' (B w) w < 0) := by
  refine ⟨fun ⟨e, he, hAB⟩ ↦ ⟨Module.End.mul_self_eq_smul_one_iff_of_forall_apply_eq hAB,
    he.exists_iff_of_forall_apply_eq hAB (0 < ·), he.exists_iff_of_forall_apply_eq hAB (· < 0)⟩,
    ?_⟩
  -- Conversely, `A² = κ` for some `κ`, and according to the sign of `κ` both `A` and `B` have
  -- normal pairs of the same elliptic, parabolic or hyperbolic type with the same parameter, or
  -- both vanish. The linear symplectomorphism matching the two pairs conjugates `A` to `B`.
  rintro ⟨hκ, hpos, hneg⟩
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨κ, hAA⟩ : ∃ κ : ℝ, A * A = κ • 1 := exists_mul_self_eq_smul_one hV ⟨A, hA⟩
  have hBB := (hκ κ).1 hAA
  have hAAv : ∀ v, A (A v) = κ • v := fun v ↦ by simpa using LinearMap.congr_fun hAA v
  have hBBw : ∀ w, B (B w) = κ • w := fun w ↦ by simpa using LinearMap.congr_fun hBB w
  -- A sign `s` taken by the Hamiltonian of `A` is taken by the Hamiltonian of `B`.
  have hsign : ∀ s : ℝ, s ≠ 0 → (∃ v, 0 < s * ω (A v) v) → ∃ w, 0 < s * ω' (B w) w := by
    rintro s hs ⟨v, hv⟩
    rcases hs.lt_or_gt with hs | hs
    · obtain ⟨w, hw⟩ := hneg.1 ⟨v, neg_of_mul_pos_right hv hs.le⟩
      exact ⟨w, mul_pos_of_neg_of_neg hs hw⟩
    · obtain ⟨w, hw⟩ := hpos.1 ⟨v, pos_of_mul_pos_right hv hs.le⟩
      exact ⟨w, mul_pos hs hw⟩
  -- A nonzero value `x` of the Hamiltonian of `A` gives a value of sign `s` with `s ^ 2 = b ^ 2`.
  have hchoose : ∀ (b : ℝ), 0 < b → ∀ x : ℝ, x ≠ 0 → ∃ s : ℝ, s ^ 2 = b ^ 2 ∧ 0 < s * x := by
    intro b hb x hx
    rcases hx.lt_or_gt with hx | hx
    · exact ⟨-b, by ring, by nlinarith⟩
    · exact ⟨b, rfl, mul_pos hb hx⟩
  rcases lt_trichotomy κ 0 with hκ0 | rfl | hκ0
  · -- Elliptic: `κ = -c²`, where `c` has the sign of the Hamiltonian of `A`, `ω(A q, q) = c`.
    obtain ⟨c, hc2, q, p, hqp, hAq, hAp⟩ :=
      exists_apply_eq_one_apply_eq_neg_smul_apply_eq_smul_of_neg_of_mul_self_eq_smul_one
        (ω := ω) hV hκ0 hAA
    have hc0 : c ≠ 0 := by rintro rfl; linarith
    have hcq : ω (A q) q = c := by simp [hAq, ← ω.neg_eq q p, hqp]
    obtain ⟨w, hcw⟩ := hsign c hc0 ⟨q, by rw [hcq]; exact mul_self_pos.2 hc0⟩
    have hκc : κ = -(c ^ 2) := by linarith
    obtain ⟨q', p', hqp', hBq, hBp, -⟩ :=
      exists_apply_eq_one_apply_eq_neg_smul_apply_eq_smul (by rw [hBBw, hκc]) hcw
    exact exists_isSymplectomorphism_forall_apply_eq_of_pair hV hW hqp hqp'
      (x₁ := 0) (y₁ := -c) (x₂ := c) (y₂ := 0) (by simp [hAq]) (by simp [hAp]) (by simp [hBq])
      (by simp [hBp])
  · rw [zero_smul] at hAA hBB
    by_cases hA0 : A = 0
    · -- Zero: then `B = 0` too, and any symplectomorphism conjugates them.
      have hB0 : B = 0 := by
        by_contra hB0
        obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 hB0
        rw [LinearMap.zero_apply] at hw
        rcases (apply_ne_zero_of_mul_self_eq_zero hW hBB hw).lt_or_gt with h | h
        · obtain ⟨v, hv⟩ := hneg.2 ⟨w, h⟩
          simp [hA0] at hv
        · obtain ⟨v, hv⟩ := hpos.2 ⟨w, h⟩
          simp [hA0] at hv
      obtain ⟨q, hq⟩ := exists_ne (0 : V)
      obtain ⟨p, hqp⟩ := ω.exists_apply_eq_one hq
      obtain ⟨q', hq'⟩ := exists_ne (0 : W)
      obtain ⟨p', hqp'⟩ := ω'.exists_apply_eq_one hq'
      exact exists_isSymplectomorphism_forall_apply_eq_of_pair hV hW hqp hqp'
        (x₁ := 0) (y₁ := 0) (x₂ := 0) (y₂ := 0) (by simp [hA0]) (by simp [hA0])
        (by simp [hB0]) (by simp [hB0])
    · -- Parabolic: `A² = 0` and `A ≠ 0`.
      obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 hA0
      rw [LinearMap.zero_apply] at hv
      obtain ⟨ε, -, hεv⟩ := hchoose 1 one_pos _ (apply_ne_zero_of_mul_self_eq_zero hV hAA hv)
      have hε0 : ε ≠ 0 := by rintro rfl; simp at hεv
      obtain ⟨w, hεw⟩ := hsign ε hε0 ⟨v, hεv⟩
      obtain ⟨q, p, hqp, hAq, hAp, -⟩ :=
        exists_apply_eq_one_apply_eq_zero_apply_eq_smul (by simpa using hAAv v) hεv
      obtain ⟨q', p', hqp', hBq, hBp, -⟩ :=
        exists_apply_eq_one_apply_eq_zero_apply_eq_smul (by simpa using hBBw w) hεw
      exact exists_isSymplectomorphism_forall_apply_eq_of_pair hV hW hqp hqp'
        (x₁ := 0) (y₁ := 0) (x₂ := ε) (y₂ := 0) (by simp [hAq]) (by simp [hAp])
        (by simp [hBq]) (by simp [hBp])
  · -- Hyperbolic: `κ = a²`.
    have ha : √κ ≠ 0 := (Real.sqrt_pos.2 hκ0).ne'
    have ha2 : √κ ^ 2 = κ := Real.sq_sqrt hκ0.le
    obtain ⟨q, p, hqp, hAq, hAp⟩ :=
      exists_apply_eq_one_apply_eq_smul_apply_eq_neg_smul hA ha (by rw [ha2, hAA])
    obtain ⟨q', p', hqp', hBq, hBp⟩ :=
      exists_apply_eq_one_apply_eq_smul_apply_eq_neg_smul hB ha (by rw [ha2, hBB])
    exact exists_isSymplectomorphism_forall_apply_eq_of_pair hV hW hqp hqp'
      (x₁ := √κ) (y₁ := 0) (x₂ := 0) (y₂ := -√κ) (by simp [hAq]) (by simp [hAp])
      (by simp [hBq]) (by simp [hBp])

/-- A quadratic form taking a negative value at `u` and a positive value at `w`, with
`B(u, w) = 0` for its polar form `B` and `ω(u, w) > 0`, is a positive multiple of the hyperbolic
block of a Darboux basis. The two vectors `√(Q w) u ± √(-Q u) w` are null for `Q`, and a rescaling
of them is a Darboux basis. -/
private theorem exists_isDarbouxBasis_eq_smul_hyperbolic_of_polar_eq_zero (hV : finrank ℝ V = 2)
    {Q : QuadraticForm ℝ V} {u w : V} (hu : Q u < 0) (hw : 0 < Q w)
    (huw : QuadraticMap.polar Q u w = 0) (hω : 0 < ω u w) :
    ∃ (b : Basis (Fin 1 × Fin 2) ℝ V) (ν : ℝ), ω.IsDarbouxBasis b ∧ 0 < ν ∧
      Q = ν • hyperbolic b 0 := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  -- In the coordinates of `(u, w)`, `Q` is the diagonal form `s² Q u + t² Q w`.
  have hQ (s t : ℝ) : Q (s • u + t • w) = s ^ 2 * Q u + t ^ 2 * Q w := by
    rw [QuadraticMap.map_add (⇑Q), QuadraticMap.map_smul, QuadraticMap.map_smul,
      QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, huw]
    simp only [smul_eq_mul, mul_zero]
    ring
  set α := √(-Q u)
  set β := √(Q w)
  have hα : 0 < α := Real.sqrt_pos.2 (neg_pos.2 hu)
  have hα2 : α ^ 2 = -Q u := Real.sq_sqrt (neg_nonneg.2 hu.le)
  have hβ2 : β ^ 2 = Q w := Real.sq_sqrt hw.le
  set k := 2 * α * β * ω u w
  have hk : 0 < k := by positivity
  set q := (k⁻¹ * β) • u + (k⁻¹ * α) • w
  set p := (-β) • u + α • w
  have hq : Q q = 0 := by
    rw [hQ]
    linear_combination (k⁻¹ ^ 2 * Q u) * hβ2 + (k⁻¹ ^ 2 * Q w) * hα2
  have hp : Q p = 0 := by
    rw [hQ]
    linear_combination (Q u) * hβ2 + (Q w) * hα2
  have hqp : ω q p = 1 := by
    rw [ω.apply_smul_add_smul]
    field_simp
    ring
  have hpolar : QuadraticMap.polar Q q p = -4 * k⁻¹ * Q u * Q w := by
    have hsum : q + p = (k⁻¹ * β + -β) • u + (k⁻¹ * α + α) • w := by
      simp only [q, p]
      module
    rw [QuadraticMap.polar, hsum, hQ, hq, hp]
    linear_combination ((k⁻¹ - 1) ^ 2 * Q u) * hβ2 + ((k⁻¹ + 1) ^ 2 * Q w) * hα2
  obtain ⟨b, hb, hbv⟩ := exists_isDarbouxBasis_coe_eq (ω := ω) (n := 1) (by omega)
    (v := fun i ↦ ![q, p] i.2) (fun _ _ ↦ ω.self_eq_zero q) (fun _ _ ↦ ω.self_eq_zero p)
    (fun i j ↦ by simp [Subsingleton.elim i j, hqp])
  have hb₀ : b (0, 0) = q := by simp [hbv]
  have hb₁ : b (0, 1) = p := by simp [hbv]
  refine ⟨b, QuadraticMap.polar Q (b (0, 0)) (b (0, 1)), hb, ?_,
    eq_polar_smul_hyperbolic_of_apply_eq_zero b (hb₀ ▸ hq) (hb₁ ▸ hp)⟩
  rw [hb₀, hb₁, hpolar]
  have : 0 < -Q u * Q w * k⁻¹ := by have := neg_pos.2 hu; positivity
  linarith

/-- **The hyperbolic normal form on a symplectic plane.** On a symplectic plane `(V, ω)`, a
quadratic form `Q` taking both a negative and a positive value is a positive multiple `ν x y` of
the hyperbolic block of some Darboux basis `(q, p)` with dual coordinates `(x, y)`. -/
theorem exists_isDarbouxBasis_eq_smul_hyperbolic (hV : finrank ℝ V = 2) {Q : QuadraticForm ℝ V}
    {u v : V} (hu : Q u < 0) (hv : 0 < Q v) :
    ∃ (b : Basis (Fin 1 × Fin 2) ℝ V) (ν : ℝ), ω.IsDarbouxBasis b ∧ 0 < ν ∧
      Q = ν • hyperbolic b 0 := by
  -- Make `v` orthogonal to `u` for the polar form `B` of `Q`: `w = v - (B(u, v) / (2 Q u)) u`
  -- still has `Q w > 0`.
  set c := -(QuadraticMap.polar Q u v / (2 * Q u))
  set w := v + c • u
  have hu0 : Q u ≠ 0 := hu.ne
  have huw : QuadraticMap.polar Q u w = 0 := by
    rw [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, QuadraticMap.polar_self,
      smul_eq_mul, nsmul_eq_mul]
    simp only [c]
    field_simp
    ring
  have hw : 0 < Q w := by
    have h : Q w = Q v - QuadraticMap.polar Q u v ^ 2 / (4 * Q u) := by
      rw [QuadraticMap.map_add (⇑Q), QuadraticMap.map_smul, QuadraticMap.polar_smul_right,
        QuadraticMap.polar_comm, smul_eq_mul, smul_eq_mul]
      simp only [c]
      field_simp
      ring
    have : QuadraticMap.polar Q u v ^ 2 / (4 * Q u) ≤ 0 :=
      div_nonpos_iff.2 (.inl ⟨sq_nonneg _, by linarith⟩)
    linarith
  -- The vectors `u` and `w` are linearly independent, so `ω(u, w) ≠ 0`.
  have hli : LinearIndependent ℝ ![u, w] := by
    refine LinearIndependent.pair_iff.2 fun s t hst ↦ ?_
    have h := congrArg (QuadraticMap.polar Q u) hst
    rw [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, QuadraticMap.polar_smul_right,
      QuadraticMap.polar_self, huw, QuadraticMap.polar_zero_right, smul_eq_mul, smul_eq_mul,
      nsmul_eq_mul, mul_zero, add_zero] at h
    have hs : s = 0 := by simpa [hu0] using h
    subst hs
    have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
    exact ⟨rfl, by simpa [hw0] using hst⟩
  have hω : ω u w ≠ 0 := fun h ↦ not_linearIndependent_of_apply_eq_zero hV h hli
  rcases hω.lt_or_gt with hω | hω
  · refine exists_isDarbouxBasis_eq_smul_hyperbolic_of_polar_eq_zero hV (u := -u) (w := w)
      (by rwa [QuadraticMap.map_neg]) hw (by rw [QuadraticMap.polar_neg_left, huw, neg_zero]) ?_
    simpa using hω
  · exact exists_isDarbouxBasis_eq_smul_hyperbolic_of_polar_eq_zero hV hu hw huw hω

end Plane

end TauCeti.SymplecticForm
