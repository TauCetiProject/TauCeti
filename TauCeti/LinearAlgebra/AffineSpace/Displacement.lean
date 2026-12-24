/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Polyhedron.Extreme
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import TauCeti.Analysis.Convex.Polyhedron.QuadraticMinimum
import TauCeti.LinearAlgebra.QuadraticForm.Basic

/-!
# Points of minimal displacement of an affine isometry

Let `h` be an affine automorphism of a module `V` whose linear part `L` preserves a positive
definite quadratic form `Q`. The *displacement* of a point `p` is `h p - p`. If `L` fixes the
displacement of `p`, then `Q (h x - x)` is minimal at `x = p`
(`TauCeti.apply_sub_self_le_of_linear_apply_sub_eq`), and the powers of `h` move `p` along a line,
`hⁿ p = p + n (h p - p)` (`TauCeti.pow_apply_eq_add_nsmul_of_linear_apply_sub_eq`).

The main result finds such a point in a prescribed polyhedron `C`, after conjugating `h` by the
reflections in the walls of `C`. The conjugations that are used satisfy a condition on signs. For
the alcoves of an affine Weyl group, the condition ensures that they do not increase the length.
This follows the argument by which He and Nie reduce elements of affine Weyl groups to elements of
minimal length in their conjugacy class.

Write `w = (h p - p) + (h⁻¹ p - p)`. For the scalar product given by `Q`, the gradient of
`x ↦ Q (h x - x)` at `p` is a negative multiple of `w`, so `w` is the direction of steepest descent.
He and Nie follow the gradient flow. Here the flow is replaced by a choice of `h` and `p ∈ C` with
the least displacement among finitely many conjugates of `h`, so the argument works over every
linearly ordered field.

## Main results

* `TauCeti.exists_mem_polyhedron_linear_apply_sub_eq`: a finite set `X` of affine isometries,
  closed under those conjugations by a reflection in a wall `H` of `C` for which `w` points out of
  `C` at some `p ∈ C ∩ H`, contains an isometry `h` whose linear part fixes the displacement of a
  point of `C`.

## References

* X. He and S. Nie, *Minimal length elements of finite Coxeter groups*, Duke Math. J. 161 (2012),
  §2.
* X. He and S. Nie, *Minimal length elements of extended affine Weyl groups*, Compositio Math. 150
  (2014), §2.
-/

public section

namespace TauCeti

/-- `AffineMap.linear_apply_vsub` for an affine automorphism of a module. -/
private lemma linear_sub_apply {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    (h : V ≃ᵃ[R] V) (x y : V) : h.linear (x - y) = h x - h y :=
  h.toAffineMap.linear_apply_vsub x y

/-- If the linear part of `h` fixes the displacement `h p - p`, the powers of `h` move `p` along a
line: `hⁿ p = p + n (h p - p)`. -/
theorem pow_apply_eq_add_nsmul_of_linear_apply_sub_eq {R V : Type*} [Ring R] [AddCommGroup V]
    [Module R V] {h : V ≃ᵃ[R] V} {p : V} (hp : h.linear (h p - p) = h p - p) (n : ℕ) :
    (h ^ n) p = p + n • (h p - p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', AffineEquiv.coe_mul, Function.comp_apply, ih, add_comm p, ← vadd_eq_add,
      h.map_vadd, map_nsmul, hp, vadd_eq_add, succ_nsmul]
    abel

variable {R V κ : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup V]
  [Module R V] {B : LinearMap.BilinForm R V}

/-- A linear map that preserves the values `B x x` of a symmetric form preserves the form. -/
private lemma apply_apply_of_apply_self (hB : LinearMap.IsSymm B) {L : V ≃ₗ[R] V}
    (hL : ∀ x, B (L x) (L x) = B x x) (x y : V) : B (L x) (L y) = B x y := by
  have h := hL (x + y)
  have h₁ : B y x = B x y := hB.eq y x
  have h₂ : B (L y) (L x) = B (L x) (L y) := hB.eq (L y) (L x)
  simp only [map_add, LinearMap.add_apply, hL, h₁, h₂] at h
  linarith

/-- **If the linear part of an affine isometry `h` fixes the displacement of `p`, then `p` has
minimal displacement.** -/
theorem apply_sub_self_le_of_linear_apply_sub_eq {Q : QuadraticForm R V} (hQ : ∀ x, 0 ≤ Q x)
    {h : V ≃ᵃ[R] V} (hh : ∀ x, Q (h.linear x) = Q x) {p : V}
    (hp : h.linear (h p - p) = h p - p) (x : V) : Q (h p - p) ≤ Q (h x - x) := by
  obtain ⟨B, hB, rfl⟩ := Q.exists_isSymm_toQuadraticMap_eq two_ne_zero.isUnit
  simp only [LinearMap.BilinMap.toQuadraticMap_apply] at hQ hh ⊢
  have hx : h x - x = (h p - p) + (h.linear (x - p) - (x - p)) := by
    rw [linear_sub_apply]
    abel
  have hperp : B (h p - p) (h.linear (x - p) - (x - p)) = 0 := by
    rw [map_sub, ← apply_apply_of_apply_self hB hh (h p - p) (x - p), hp, sub_self]
  rw [hx]
  generalize h.linear (x - p) - (x - p) = y at hperp ⊢
  generalize h p - p = d at hperp ⊢
  simpa [hperp, (hB.eq d y).symm.trans hperp] using hQ y

/-- The reflection `x ↦ x - f x • v`, with `2 B(v, x) = B(v, v) f(x)`, preserves `B`. -/
private lemma apply_reflection (hB : LinearMap.IsSymm B) {f : Module.Dual R V} {v : V}
    (hv : ∀ x, 2 * B v x = B v v * f x) (x : V) :
    B (x - f x • v) (x - f x • v) = B x x := by
  have hsymm : B x v = B v x := (hB.eq x v)
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hsymm]
  linear_combination (-f x) * hv x

/-- Conjugation by a reflection `s` fixing `p` reflects the displacement of `p`. -/
private lemma conj_reflection_apply_sub {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    {f : Module.Dual R V} {c : R} {v p : V} {s : V ≃ᵃ[R] V} (hs : ∀ x, s x = x - (f x - c) • v)
    (hp : f p = c) (h : V ≃ᵃ[R] V) :
    (s * h * s⁻¹) p - p = (h p - p) - f (h p - p) • v := by
  have hsp : s⁻¹ p = p := by
    rw [AffineEquiv.inv_def, AffineEquiv.symm_apply_eq, hs, hp, sub_self, zero_smul, sub_zero]
  rw [AffineEquiv.coe_mul, AffineEquiv.coe_mul, Function.comp_apply, Function.comp_apply, hsp, hs,
    map_sub, hp]
  abel

/-- At a point of a polyhedron where the direction of steepest descent of the displacement of `h`
points into the polyhedron, that direction is zero if the displacement is minimal. -/
private lemma eq_zero_of_isMinOn [Finite κ] (hB : LinearMap.IsSymm B)
    (hpos : B.toQuadraticMap.PosDef) {f : κ → Module.Dual R V} {c : κ → R} {h : V ≃ᵃ[R] V}
    (hh : ∀ x y, B (h.linear x) (h.linear y) = B x y) {p : V} (hp : p ∈ polyhedron f c)
    (hmin : ∀ q ∈ polyhedron f c, B (h p - p) (h p - p) ≤ B (h q - q) (h q - q))
    (hact : ∀ k ∈ activeSet f c p, 0 ≤ f k ((h p - p) + (h⁻¹ p - p))) :
    (h p - p) + (h⁻¹ p - p) = 0 := by
  set w := (h p - p) + (h⁻¹ p - p) with hw
  by_contra hne
  have hww : 0 < B w w := hpos w hne
  obtain ⟨t, ht, hslack⟩ := exists_pos_forall_add_smul_mem_polyhedron hp w
  set e := h.linear w - w with he
  have hee : 0 ≤ B e e := hpos.nonneg e
  -- The derivative of half the squared displacement in the direction `w` is `-B(w, w)`.
  have hd : h.linear (p - h⁻¹ p) = h p - p := by
    rw [linear_sub_apply, AffineEquiv.inv_def, h.apply_symm_apply]
  have hde : B (h p - p) e = -B w w := by
    rw [he, map_sub, ← hd, hh, hd, ← LinearMap.sub_apply, ← map_sub, ← LinearMap.neg_apply,
      ← map_neg, hw]
    congr 2
    abel
  -- Take a step `s` in the direction `w` that is short enough.
  set s := min t (B w w / (B e e + 1)) with hs
  have hs0 : 0 < s := lt_min ht (by positivity)
  have hse : s * B e e ≤ B w w := by
    have := (le_div_iff₀ (by positivity)).mp (min_le_right t (B w w / (B e e + 1)))
    rw [← hs] at this
    linarith
  have hle := hmin _ (hslack s (by rw [abs_of_pos hs0]; exact min_le_left _ _)
    fun k hk ↦ mul_nonneg hs0.le (hact k hk))
  have hstep : h (p + s • w) - (p + s • w) = (h p - p) + s • e := by
    rw [add_comm p, ← vadd_eq_add, h.map_vadd, vadd_eq_add, vadd_eq_add, map_smul, he, smul_sub]
    abel
  have hsymm : B e (h p - p) = B (h p - p) e := hB.eq _ _
  rw [hstep] at hle
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hsymm,
    hde] at hle
  nlinarith

/-- **Reduction to minimal displacement.** Let `C = {x | ∀ k, c k ≤ f k x}` be a polyhedron with an
interior point `z`, let `Q` be a positive definite quadratic form, and let `s k` be the orthogonal
reflection in the wall `f k = c k`, with normal vector `v k`. Let `X` be a nonempty finite set of
affine isometries. Suppose that `X` contains `s k * h * (s k)⁻¹` whenever `h ∈ X` and there is a
point `p ∈ C` on the wall `f k = c k` with `f k (h p) + f k (h⁻¹ p) < 2 c k`. Then there are `h ∈ X`
and `p ∈ C` such that the linear part of `h` fixes the displacement `h p - p`. -/
theorem exists_mem_polyhedron_linear_apply_sub_eq [FiniteDimensional R V] [Finite κ]
    {Q : QuadraticForm R V} (hQ : Q.PosDef) {f : κ → Module.Dual R V} {c : κ → R} {v : κ → V}
    {s : κ → V ≃ᵃ[R] V} (hv₀ : ∀ k, v k ≠ 0)
    (hv : ∀ k x, QuadraticMap.polar Q (v k) x = Q (v k) * f k x)
    (hs : ∀ k x, s k x = x - (f k x - c k) • v k) {z : V} (hz : ∀ k, c k < f k z)
    {X : Set (V ≃ᵃ[R] V)} (hX : X.Finite) (hne : X.Nonempty)
    (hiso : ∀ h ∈ X, ∀ x, Q (h.linear x) = Q x)
    (hconj : ∀ h ∈ X, ∀ p ∈ polyhedron f c, ∀ k ∈ activeSet f c p,
      f k (h p) + f k (h⁻¹ p) < 2 * c k → s k * h * (s k)⁻¹ ∈ X) :
    ∃ h ∈ X, ∃ p ∈ polyhedron f c, h.linear (h p - p) = h p - p := by
  obtain ⟨B, hB, rfl⟩ := Q.exists_isSymm_toQuadraticMap_eq two_ne_zero.isUnit
  have hv' (k : κ) (x : V) : 2 * B (v k) x = B (v k) (v k) * f k x := by
    have h : B x (v k) = B (v k) x := hB.eq x (v k)
    simpa [LinearMap.BilinMap.polar_toQuadraticMap, h, two_mul] using hv k x
  simp only [LinearMap.BilinMap.toQuadraticMap_apply] at hiso
  have hzC : z ∈ polyhedron f c := mem_polyhedron.mpr fun k ↦ (hz k).le
  -- Choose `p ∈ C` such that some `h₀ ∈ X` has the least displacement on `C` at `p`, over all `X`.
  choose q hq hqmin using fun h : V ≃ᵃ[R] V ↦ exists_isMinOn_polyhedron hQ.nonneg
    (h.toAffineMap - AffineMap.id R V) (f := f) (c := c) ⟨z, hzC⟩
  simp only [isMinOn_iff, FunLike.coe_sub, Pi.sub_apply, AffineEquiv.coe_toAffineMap,
    AffineMap.id_apply, LinearMap.BilinMap.toQuadraticMap_apply] at hqmin
  obtain ⟨h₀, hh₀, hmin₀⟩ := Set.exists_min_image X
    (fun h ↦ B (h (q h) - q h) (h (q h) - q h)) hX hne
  set p := q h₀
  have hpC : p ∈ polyhedron f c := hq h₀
  -- Among the elements of `X` with this displacement at `p`, take the one whose direction of
  -- descent `w` points most towards `z`.
  let w (h : V ≃ᵃ[R] V) : V := (h p - p) + (h⁻¹ p - p)
  obtain ⟨h, ⟨hhX, hhp⟩, hmax⟩ := Set.exists_max_image
    {h ∈ X | B (h p - p) (h p - p) = B (h₀ p - p) (h₀ p - p)} (fun h ↦ B (w h) (z - p))
    (hX.subset (Set.sep_subset _ _)) ⟨h₀, hh₀, rfl⟩
  have hmin (r : V) (hr : r ∈ polyhedron f c) : B (h p - p) (h p - p) ≤ B (h r - r) (h r - r) :=
    hhp.trans_le ((hmin₀ h hhX).trans (hqmin h r hr))
  -- Then `w` points into `C`: otherwise conjugate by the reflection in a wall.
  have hact (k : κ) (hk : k ∈ activeSet f c p) : 0 ≤ f k (w h) := by
    rw [mem_activeSet] at hk
    by_contra! hlt
    have hmem : s k * h * (s k)⁻¹ ∈ X := hconj h hhX p hpC k (mem_activeSet.mpr hk) <| by
      simp only [w, map_add, map_sub, hk] at hlt
      linarith
    have hconjp := conj_reflection_apply_sub (hs k) hk h
    have hw' : w (s k * h * (s k)⁻¹) = w h - f k (w h) • v k := by
      simp only [w, conj_inv, conj_reflection_apply_sub (hs k) hk, map_add, add_smul]
      abel
    have hle := hmax _ ⟨hmem, by rw [hconjp, apply_reflection hB (hv' k), hhp]⟩
    have hvz : 0 < B (v k) (z - p) := by
      have hvv : 0 < B (v k) (v k) := hQ _ (hv₀ k)
      have := mul_pos hvv (sub_pos.mpr (hz k))
      rw [← hk, ← map_sub, ← hv'] at this
      linarith
    rw [hw', map_sub B, map_smul B, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hle
    nlinarith
  refine ⟨h, hhX, p, hpC, ?_⟩
  have hw := eq_zero_of_isMinOn hB hQ (apply_apply_of_apply_self hB (hiso h hhX)) hpC hmin hact
  have hd : h p - p = p - h⁻¹ p := by rw [← sub_eq_zero, ← hw]; abel
  conv_lhs => rw [hd]
  rw [linear_sub_apply, AffineEquiv.inv_def, h.apply_symm_apply]

end TauCeti
