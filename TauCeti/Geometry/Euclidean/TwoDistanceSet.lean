/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Group.AddTorsor
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Sym.Card
import TauCeti.Analysis.InnerProductSpace.CompleteSquare
import TauCeti.Geometry.Euclidean.Equidistant

/-!
# Blokhuis's bound for two-distance sets

A finite set of points of a Euclidean space of dimension `n` in which any two distinct points are
at one of two given distances `a` and `b` has at most `C(n + 2, 2) = (n + 1)(n + 2) / 2` points.
The numbers `a` and `b` may coincide. The bound is due to Blokhuis; Larman, Rogers and Seidel had
proved the bound `(n + 1)(n + 4) / 2`.

## Main results

* `Finset.card_le_choose_of_dist_eq_or_eq`: Blokhuis's bound, for a finite set of points of a
  Euclidean affine space whose space of translations has finite dimension `n`.

## References

* J. Matoušek, *Thirty-three Miniatures: Mathematical and Algorithmic Applications of Linear
  Algebra*, Student Mathematical Library 53, AMS (2010), Miniature 15, Theorem, p. 50, and Remark,
  p. 51 (page numbers of the author's preliminary version).
* D. G. Larman, C. A. Rogers and J. J. Seidel, *On two-distance sets in Euclidean space*,
  Bull. London Math. Soc. 9 (1977), 261–267.
* A. Blokhuis, *A new upper bound for the cardinality of 2-distance sets in Euclidean space*,
  Ann. Discrete Math. 20 (1984), 65–66.
-/

public section

noncomputable section

open Finset Module Submodule
open scoped RealInnerProductSpace

namespace Finset

section Differences

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A fourth difference along the line `t ↦ t • y`, from the values at `t = 0, ±1, ±2`: if
`t ↦ F (t • y)` is a polynomial of degree at most four, `fourthDiff y F` is `24` times its
coefficient of `t⁴`. -/
private def fourthDiff (y : V) : (V → ℝ) →ₗ[ℝ] ℝ :=
  let ev : V → (V → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj
  ev ((2 : ℝ) • y) + ev ((-2 : ℝ) • y) - (4 : ℝ) • (ev ((1 : ℝ) • y) + ev ((-1 : ℝ) • y)) +
    (6 : ℝ) • ev ((0 : ℝ) • y)

/-- A third difference along the line `t ↦ t • y`, from the values at `t = ±1, ±2`: if
`t ↦ F (t • y)` is a polynomial of degree at most four, `thirdDiff y F` is `12` times its
coefficient of `t³`. -/
private def thirdDiff (y : V) : (V → ℝ) →ₗ[ℝ] ℝ :=
  let ev : V → (V → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj
  ev ((2 : ℝ) • y) - ev ((-2 : ℝ) • y) - (2 : ℝ) • (ev ((1 : ℝ) • y) - ev ((-1 : ℝ) • y))

end Differences

section Seminormed

variable {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [InnerProductSpace ℝ V] in
/-- The polynomial function attached to the point `p`: it is nonzero at `p` when `a` and `b` are,
and vanishes at the points at distance `a` or `b` from `p`. -/
private def blokhuisFun (a b : ℝ) (p : V) (x : V) : ℝ :=
  (‖x - p‖ ^ 2 - a ^ 2) * (‖x - p‖ ^ 2 - b ^ 2)

/-- `blokhuisFun a b p` along the line `t ↦ t • y`, as a polynomial in `t`. -/
private lemma blokhuisFun_smul (a b t : ℝ) (y p : V) :
    blokhuisFun a b p (t • y) = (‖y‖ ^ 2 * t ^ 2 - 2 * ⟪y, p⟫ * t + ‖p‖ ^ 2 - a ^ 2) *
      (‖y‖ ^ 2 * t ^ 2 - 2 * ⟪y, p⟫ * t + ‖p‖ ^ 2 - b ^ 2) := by
  have h := TauCeti.norm_add_smul_sub_sq (0 : V) y p t
  rw [zero_add, zero_sub, norm_neg, inner_neg_right] at h
  rw [blokhuisFun, h]
  ring

private lemma fourthDiff_blokhuisFun (a b : ℝ) (y p : V) :
    fourthDiff y (blokhuisFun a b p) = 24 * ‖y‖ ^ 4 := by
  simp only [fourthDiff, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, blokhuisFun_smul, smul_eq_mul]
  ring

private lemma thirdDiff_blokhuisFun (a b : ℝ) (y p : V) :
    thirdDiff y (blokhuisFun a b p) = -48 * ‖y‖ ^ 2 * ⟪y, p⟫ := by
  simp only [thirdDiff, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    blokhuisFun_smul, smul_eq_mul]
  ring

omit [InnerProductSpace ℝ V] in
/-- If any two distinct points of `s` are at distance `a` or `b`, then `blokhuisFun a b p`
vanishes at the points of `s` other than `p`, so a weighted sum of its values over `s` is the
weight of `p` times `a² b²`. -/
private lemma sum_mul_blokhuisFun {s : Finset V} {a b : ℝ}
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ‖x - y‖ = a ∨ ‖x - y‖ = b) (c : s → ℝ) (p : s) :
    ∑ k : s, c k * blokhuisFun a b (p : V) (k : V) = c p * (a ^ 2 * b ^ 2) := by
  rw [sum_eq_single p (fun k _ hkp ↦ ?_) (by simp)]
  · simp [blokhuisFun]
  · rcases h k k.property p p.property (Subtype.coe_injective.ne hkp) with hd | hd <;>
      simp [blokhuisFun, hd]

end Seminormed

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type*} [Fintype ι]

/-- The affine coordinate functions for an orthonormal basis `e`: the constant `1` and the
coordinates `x ↦ ⟪e j, x⟫`. -/
private def coordFun (e : OrthonormalBasis ι ℝ V) : Option ι → V → ℝ
  | none => fun _ ↦ 1
  | some j => fun x ↦ ⟪e j, x⟫

/-- The functions `‖x‖⁴`, `⟪e j, x⟫ ‖x‖²`, `⟪e i, x⟫ ⟪e j, x⟫` and the affine coordinate functions,
whose span contains every `blokhuisFun a b p`. -/
private def blokhuisGen (e : OrthonormalBasis ι ℝ V) : Option ι ⊕ Sym2 ι ⊕ Option ι → V → ℝ
  | .inl none => fun x ↦ ‖x‖ ^ 4
  | .inl (some j) => fun x ↦ ⟪e j, x⟫ * ‖x‖ ^ 2
  | .inr (.inl z) => fun x ↦ (z.map fun i ↦ ⟪e i, x⟫).mul
  | .inr (.inr o) => coordFun e o

/-- Every `blokhuisFun a b p` lies in the span of the functions `blokhuisGen e`. -/
private lemma blokhuisFun_mem_span (e : OrthonormalBasis ι ℝ V) (a b : ℝ) (p : V) :
    blokhuisFun a b p ∈ span ℝ (Set.range (blokhuisGen e)) := by
  set W := span ℝ (Set.range (blokhuisGen e))
  have hgen (k : Option ι ⊕ Sym2 ι ⊕ Option ι) : blokhuisGen e k ∈ W :=
    subset_span (Set.mem_range_self k)
  -- A function that is pointwise a combination, indexed by `ι`, of functions in `W` lies in `W`.
  have hmem {f : V → ℝ} (w : ι → ℝ) {g : ι → V → ℝ} (hg : ∀ j, g j ∈ W)
      (hf : ∀ x, f x = ∑ j, w j * g j x) : f ∈ W := by
    rw [show f = ∑ j, w j • g j from funext fun x ↦ by simp [hf]]
    exact sum_smul_mem W w fun j _ ↦ hg j
  -- The functions `⟪p, x⟫`, `⟪p, x⟫ ‖x‖²`, `⟪e i, x⟫ ⟪p, x⟫`, `⟪p, x⟫²` and `‖x‖²` lie in `W`.
  have hlin : (fun x ↦ ⟪p, x⟫) ∈ W :=
    hmem (fun j ↦ ⟪p, e j⟫) (fun j ↦ hgen (.inr (.inr (some j)))) fun x ↦ by
      simp [blokhuisGen, coordFun, e.sum_inner_mul_inner]
  have hcub : (fun x ↦ ⟪p, x⟫ * ‖x‖ ^ 2) ∈ W :=
    hmem (fun j ↦ ⟪p, e j⟫) (fun j ↦ hgen (.inl (some j))) fun x ↦ by
      simp only [blokhuisGen]
      rw [← e.sum_inner_mul_inner p x, sum_mul]
      exact sum_congr rfl fun j _ ↦ by ring
  have hmul (i : ι) : (fun x ↦ ⟪e i, x⟫ * ⟪p, x⟫) ∈ W :=
    hmem (fun j ↦ ⟪p, e j⟫) (fun j ↦ hgen (.inr (.inl s(i, j)))) fun x ↦ by
      simp only [blokhuisGen, Sym2.map_mk, Sym2.mul_mk]
      rw [← e.sum_inner_mul_inner p x, mul_sum]
      exact sum_congr rfl fun j _ ↦ by ring
  have hquad : (fun x ↦ ⟪p, x⟫ * ⟪p, x⟫) ∈ W :=
    hmem (fun i ↦ ⟪p, e i⟫) hmul fun x ↦ by
      simp_rw [← mul_assoc]
      rw [← sum_mul, e.sum_inner_mul_inner]
  have hsq : (fun x : V ↦ ‖x‖ ^ 2) ∈ W :=
    hmem (fun _ ↦ 1) (fun j ↦ hgen (.inr (.inl s(j, j)))) fun x ↦ by
      simp only [blokhuisGen, Sym2.map_mk, Sym2.mul_mk, one_mul, ← sq, e.sum_sq_inner_right]
  -- Expanding `‖x - p‖² = ‖x‖² - 2 ⟪p, x⟫ + ‖p‖²` writes `blokhuisFun a b p` in terms of these.
  have : blokhuisFun a b p = blokhuisGen e (.inl none) - (4 : ℝ) • (fun x ↦ ⟪p, x⟫ * ‖x‖ ^ 2) +
      (4 : ℝ) • (fun x ↦ ⟪p, x⟫ * ⟪p, x⟫) + (2 * ‖p‖ ^ 2 - a ^ 2 - b ^ 2) • (fun x ↦ ‖x‖ ^ 2) -
      (2 * (2 * ‖p‖ ^ 2 - a ^ 2 - b ^ 2)) • (fun x ↦ ⟪p, x⟫) +
      ((‖p‖ ^ 2 - a ^ 2) * (‖p‖ ^ 2 - b ^ 2)) • blokhuisGen e (.inr (.inr none)) := by
    funext x
    simp only [blokhuisFun, blokhuisGen, coordFun, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, norm_sub_sq_real, real_inner_comm x p]
    ring
  rw [this]
  exact add_mem (sub_mem (add_mem (add_mem (sub_mem (hgen _) (smul_mem W _ hcub))
    (smul_mem W _ hquad)) (smul_mem W _ hsq)) (smul_mem W _ hlin)) (smul_mem W _ (hgen _))

private lemma fourthDiff_coordFun (e : OrthonormalBasis ι ℝ V) (y : V) (o : Option ι) :
    fourthDiff y (coordFun e o) = 0 := by
  cases o <;> simp only [fourthDiff, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.proj_apply, coordFun, real_inner_smul_right, smul_eq_mul] <;>
    ring

private lemma thirdDiff_coordFun (e : OrthonormalBasis ι ℝ V) (y : V) (o : Option ι) :
    thirdDiff y (coordFun e o) = 0 := by
  cases o <;> simp only [thirdDiff, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, coordFun, real_inner_smul_right, smul_eq_mul] <;> ring

/-- In a vanishing combination of the functions `blokhuisFun a b p`, for `p ∈ s`, and the affine
coordinate functions, written as the vanishing of its image under every linear functional, the
weights `c p` of the former add up to `0`, and so do the vectors `c p • p`. -/
private lemma sum_eq_zero_and_sum_smul_eq_zero [Nontrivial V] (e : OrthonormalBasis ι ℝ V)
    {s : Finset V} {a b : ℝ} {c : s → ℝ} {d : Option ι → ℝ}
    (hcd : ∀ φ : (V → ℝ) →ₗ[ℝ] ℝ,
      ∑ p : s, c p * φ (blokhuisFun a b p) + ∑ o, d o * φ (coordFun e o) = 0) :
    ∑ p, c p = 0 ∧ ∑ p : s, c p • (p : V) = 0 := by
  constructor
  · -- The coefficient of `t⁴` along a line `t ↦ t • y` with `y ≠ 0`.
    obtain ⟨y, hy⟩ := exists_ne (0 : V)
    have := hcd (fourthDiff y)
    simp only [fourthDiff_blokhuisFun, fourthDiff_coordFun, mul_zero, sum_const_zero, add_zero,
      ← sum_mul] at this
    exact (mul_eq_zero.mp this).resolve_right
      (mul_ne_zero (by norm_num) (pow_ne_zero _ (norm_ne_zero_iff.mpr hy)))
  · -- The coefficient of `t³` along the line through `q = ∑ p, c p • p` is `-4 ‖q‖⁴`.
    have := hcd (thirdDiff (∑ p : s, c p • (p : V)))
    simp only [thirdDiff_blokhuisFun, thirdDiff_coordFun, mul_zero, sum_const_zero,
      add_zero] at this
    generalize hQ : ∑ p : s, c p • (p : V) = Q at this ⊢
    have h2 : ∑ p : s, c p * (-48 * ‖Q‖ ^ 2 * ⟪Q, (p : V)⟫) = -48 * ‖Q‖ ^ 2 * ⟪Q, Q⟫ := by
      rw [← hQ, inner_sum, mul_sum]
      exact sum_congr rfl fun p _ ↦ by rw [real_inner_smul_right]; ring
    rw [h2, real_inner_self_eq_norm_sq] at this
    simpa using this

/-- If any two distinct points of `s` are at distance `a` or `b`, then in a vanishing combination
of the functions `blokhuisFun a b p`, for `p ∈ s`, and the affine coordinate functions, written as
the vanishing of its image under every linear functional, the weights of the former vanish. -/
private lemma eq_zero_of_blokhuisFun [Nontrivial V] (e : OrthonormalBasis ι ℝ V) {s : Finset V}
    {a b : ℝ} (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ‖x - y‖ = a ∨ ‖x - y‖ = b) {c : s → ℝ}
    {d : Option ι → ℝ} (hcd : ∀ φ : (V → ℝ) →ₗ[ℝ] ℝ,
      ∑ p : s, c p * φ (blokhuisFun a b p) + ∑ o, d o * φ (coordFun e o) = 0) (p : s) :
    c p = 0 := by
  classical
  obtain ⟨hS, hQ⟩ := sum_eq_zero_and_sum_smul_eq_zero e hcd
  by_cases hab : a ≠ 0 ∧ b ≠ 0
  · -- Evaluating at the points of `s`, weighted by `c`, gives `a² b² ∑ p, c p ^ 2 = 0`.
    have hχc (o : Option ι) : ∑ k : s, c k * coordFun e o (k : V) = 0 := by
      cases o with
      | none => simpa [coordFun] using hS
      | some j =>
        simpa [coordFun, inner_sum, real_inner_smul_right, mul_comm] using
          congrArg (fun v ↦ ⟪e j, v⟫) hQ
    have := hcd (∑ k : s, c k • (LinearMap.proj (k : V) : (V → ℝ) →ₗ[ℝ] ℝ))
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
      sum_mul_blokhuisFun h, hχc, mul_zero, sum_const_zero, add_zero] at this
    have hsq : ∑ p, c p ^ 2 = 0 := by
      rw [← mul_left_inj' (by simp [hab.1, hab.2] : a ^ 2 * b ^ 2 ≠ 0), zero_mul, sum_mul,
        ← this]
      exact sum_congr rfl fun p _ ↦ by ring
    exact (sum_sq_eq_zero_iff _ _).mp hsq p (mem_univ p)
  · -- Otherwise distinct points of `s` are at one distance `r`, so `s` is affinely independent.
    set r := if a = 0 then b else a
    have hr : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ‖x - y‖ = r := fun x hx y hy hxy ↦ by
      have hne : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
      rcases h x hx y hy hxy with hd | hd <;> by_cases ha : a = 0 <;> simp_all [r]
    have hai : AffineIndependent ℝ (fun p : s ↦ (p : V)) := by
      by_cases hr0 : r = 0
      · have : Subsingleton s := ⟨fun x y ↦ Subtype.ext <| by_contra fun hxy ↦
          norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy) ((hr x x.property y y.property hxy).trans hr0)⟩
        exact affineIndependent_of_subsingleton ℝ _
      · refine TauCeti.affineIndependent_of_pairwise_dist_eq hr0 fun x y hxy ↦ ?_
        simpa [dist_eq_norm] using hr x x.property y y.property (Subtype.coe_injective.ne hxy)
    exact affineIndependent_iff.mp hai univ c hS hQ p (mem_univ p)

/-- If any two distinct points of `s` are at distance `a` or `b`, the functions
`blokhuisFun a b p`, for `p ∈ s`, and the affine coordinate functions are linearly independent. -/
private lemma linearIndependent_blokhuisFun [Nontrivial V] (e : OrthonormalBasis ι ℝ V)
    (s : Finset V) {a b : ℝ} (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ‖x - y‖ = a ∨ ‖x - y‖ = b) :
    LinearIndependent ℝ (Sum.elim (fun p : s ↦ blokhuisFun a b (p : V)) (coordFun e)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  -- Apply linear functionals on `V → ℝ` to the vanishing combination.
  have key (φ : (V → ℝ) →ₗ[ℝ] ℝ) : ∑ p : s, g (.inl p) * φ (blokhuisFun a b p) +
      ∑ o, g (.inr o) * φ (coordFun e o) = 0 := by
    simpa [Fintype.sum_sum_type] using congrArg φ hg
  have hc0 := eq_zero_of_blokhuisFun e h key
  -- What is left is a vanishing affine function, whose coefficients vanish.
  have hd0 : g (.inr none) = 0 := by simpa [hc0, coordFun] using key (LinearMap.proj 0)
  rintro (p | _ | j)
  · exact hc0 p
  · exact hd0
  · simpa [hc0, hd0, coordFun, orthonormal_iff_ite.mp e.orthonormal] using
      key (LinearMap.proj (e j))

/-- **Blokhuis's bound.** If any two distinct points of a finite set `s` of points of a Euclidean
affine space are at distance `a` or `b`, then `s` has at most `C(n + 2, 2)` points, where `n` is
the dimension of the space. -/
theorem card_le_choose_of_dist_eq_or_eq {P : Type*} [FiniteDimensional ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] (s : Finset P) (a b : ℝ)
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → dist x y = a ∨ dist x y = b) :
    #s ≤ (finrank ℝ V + 2).choose 2 := by
  classical
  have hchoose : (finrank ℝ V + 2).choose 2 = finrank ℝ V + 1 + (finrank ℝ V + 1).choose 2 := by
    rw [Nat.choose_succ_succ', Nat.choose_one_right]
  obtain rfl | ⟨o, -⟩ := s.eq_empty_or_nonempty
  · simp
  -- Translate the points to vectors by subtracting `o`.
  rw [← card_image_of_injective s (vsub_left_injective o)]
  set t := s.image (· -ᵥ o)
  have ht : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → ‖x - y‖ = a ∨ ‖x - y‖ = b := by
    simp only [t, mem_image]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    rw [vsub_sub_vsub_cancel_right, ← dist_eq_norm_vsub V]
    exact h x hx y hy fun hxy' ↦ hxy (hxy' ▸ rfl)
  rcases subsingleton_or_nontrivial V with hV | hV
  · have := card_le_one_of_subsingleton t
    omega
  -- The `#t + n + 1` independent functions lie in the span of `(n + 1)(n + 4) / 2` functions.
  let e := stdOrthonormalBasis ℝ V
  have hle := linearIndependent_le_span' _ (linearIndependent_blokhuisFun e t ht)
    (Set.range (blokhuisGen e)) (by
      rintro _ ⟨p | o, rfl⟩
      · simp only [Sum.elim_inl]
        exact blokhuisFun_mem_span e a b p
      · simp only [Sum.elim_inr]
        exact subset_span (Set.mem_range.mpr ⟨.inr (.inr o), by simp [blokhuisGen]⟩))
  have hrange := Fintype.card_range_le (blokhuisGen e)
  rw [Cardinal.mk_fintype, Nat.cast_le] at hle
  simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_coe, Sym2.card,
    Fintype.card_fin] at hle hrange
  omega

end Finset
