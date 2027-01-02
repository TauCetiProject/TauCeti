/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.SuperexponentialDecay
public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Enveloping
import TauCeti.RepresentationTheory.Continuous.OneParameter.Restriction
import TauCeti.RepresentationTheory.Continuous.StronglyContinuous

/-!
# Coefficients of invariant pairings along a one-parameter group

Let `π` and `ρ` be representations of a Lie group `G` on normed spaces `V` and `W`, and let
`B : W × V → F` be a continuous invariant pairing, `B (ρ g w) (π g v) = B w v`. The pairing is only
assumed to be real-bilinear, so that the inner product of a unitary representation is included. This
file studies the coefficients `t ↦ B w (π(exp tX) v)` of smooth vectors, for `X` in the Lie algebra,
by means of the eigenvectors of `ad X`.

If `⁅X, Y⁆ = c • Y`, then `dπ(Y)` can be moved across the pairing at the cost of the factor
`-exp (c t)`. This has two consequences. If moreover `⁅X, Y'⁆ = -c • Y'`, then the coefficient of
`dπ(Y) v` can be computed from those of `dπ(Y + Y')` and `dρ(Y + Y')`; for a reductive Lie algebra
with Cartan involution `θ`, this expresses the action of a root vector `Y` through that of
`Y + θ Y`, which is fixed by `θ`. If a space `N` of smooth vectors is spanned by the vectors
`dπ(Y) v`, where `v ∈ N` and `Y` has an eigenvalue at most `-δ < 0`, then the coefficients of `N`
decay faster than every exponential.

## Main results

* `ContRepresentation.exists_norm_apply_lieExp_smul_le`: the operators `π(exp tX)` grow at most
  exponentially on smooth vectors.
* `ContRepresentation.IsLieSmoothVector.apply_lieExp_smul_lieDerivative`: `π(exp tX)` commutes with
  `dπ(Y)` up to the factor `exp (c t)`, for an eigenvector `Y` of `ad X` of eigenvalue `c`.
* `ContRepresentation.apply_lieDerivative_left`: the derived actions are skew-adjoint.
* `ContRepresentation.apply_lieExp_smul_lieDerivative_right`: an eigenvector of `ad X` is moved
  across the pairing.
* `ContRepresentation.apply_lieExp_smul_lieDerivative_eq_add`: the coefficient of `dπ(Y) v` in terms
  of the actions of `Y + Y'`.
* `ContRepresentation.superexponentialDecay_apply_lieExp_smul`: superexponential decay.

## References

* W. Casselman, D. Miličić, *Asymptotic behavior of matrix coefficients of admissible
  representations*, Duke Math. J. 49 (1982), 869–930, for the expression of a root vector
  through the elements fixed by `θ`.
* N. R. Wallach, *Real Reductive Groups I*, Academic Press (1988), Chapter 4.
-/

public section

open Asymptotics Filter Manifold Module Set TauCeti TauCeti.Lie
open scoped ContDiff Manifold

namespace ContRepresentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [BoundarylessManifold I G]
  {V W F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {R S : Type*} [Ring R] [Module R V] [Ring S] [Module S W]
  {π : ContRepresentation R G V} {ρ : ContRepresentation S G W}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- **Exponential growth on smooth vectors.** The operators `π(exp tX)`, for `t ≥ 0`, grow at most
exponentially on the space of smooth vectors. Neither strong continuity of `π` nor completeness of
`V` is assumed. -/
theorem exists_norm_apply_lieExp_smul_le {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 V]
    [IsScalarTower ℝ 𝕜 V] (π : ContRepresentation 𝕜 G V) (X : LeftInvariantDerivation I G) :
    ∃ a M : ℝ, ∀ v, IsLieSmoothVector I π v → ∀ t : ℝ, 0 ≤ t →
      ‖π (lieExp (t • X)) v‖ ≤ M * Real.exp (a * t) * ‖v‖ := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have : LocallyCompactSpace G := Manifold.locallyCompact_of_finiteDimensional I
  -- By Baire's theorem the operators are bounded on smooth vectors, uniformly for `t ∈ [0, 1]`.
  obtain ⟨C, hC⟩ : ∃ C : ℝ, 1 ≤ C ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, IsLieSmoothVector I π v →
      ‖π (lieExp (s • X)) v‖ ≤ C * ‖v‖ := by
    let σ := π.subrepresentation (lieSmoothVectors I π) fun g v hv ↦
      (mem_lieSmoothVectors I π).2 (((mem_lieSmoothVectors I π).1 hv).apply g)
    have hσ (v : lieSmoothVectors I π) : Continuous fun g ↦ σ g v :=
      continuous_induced_rng.2 <| ((isLieSmoothVector_iff I π).1
        ((mem_lieSmoothVectors I π).1 v.property)).continuous.congr fun g ↦ by simp [σ]
    obtain ⟨C, -, hC⟩ := exists_norm_apply_le_of_isCompact_of_baire hσ
      (isCompact_Icc.image (continuous_lieExp_smul X))
    refine ⟨max C 1, le_max_right _ _, fun s hs v hv ↦ ?_⟩
    have h := hC _ ⟨s, hs, rfl⟩ ⟨v, (mem_lieSmoothVectors I π).2 hv⟩
    exact (by simpa [σ] using h : _ ≤ C * ‖v‖).trans (by gcongr; exact le_max_left _ _)
  have hpow (n : ℕ) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (v : V) (hv : IsLieSmoothVector I π v) :
      ‖π (lieExp ((n + s) • X)) v‖ ≤ C ^ n * (C * ‖v‖) := by
    induction n with
    | zero => simpa using hC.2 s hs v hv
    | succ n ih =>
      have h : ((n + 1 : ℕ) + s : ℝ) = 1 + (n + s) := by push_cast; ring
      rw [h, lieExp_add_smul, map_mul, mul_apply_eq_comp, pow_succ', mul_assoc]
      exact (hC.2 1 (by simp) _ (hv.apply _)).trans
        (mul_le_mul_of_nonneg_left ih (zero_le_one.trans hC.1))
  have hC₀ : 0 < C := zero_lt_one.trans_le hC.1
  refine ⟨Real.log C, C, fun v hv t ht ↦ ?_⟩
  have h := hpow ⌊t⌋₊ (t - ⌊t⌋₊)
    ⟨sub_nonneg.2 (Nat.floor_le ht), by linarith [Nat.lt_floor_add_one t]⟩ v hv
  rw [add_sub_cancel] at h
  refine h.trans ?_
  rw [mul_comm C (Real.exp _), mul_assoc, Real.exp_mul, Real.exp_log hC₀]
  gcongr
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hC.1 (Nat.floor_le ht)

/-- **The one-parameter group of `X` scales the derived action of an eigenvector of `ad X`.** If
`⁅X, Y⁆ = c • Y`, then `π(exp tX) dπ(Y) v = exp (c t) • dπ(Y) π(exp tX) v` for smooth `v`. -/
theorem IsLieSmoothVector.apply_lieExp_smul_lieDerivative {X Y : LeftInvariantDerivation I G}
    {c : ℝ} (hY : ⁅X, Y⁆ = c • Y) {v : V} (hv : IsLieSmoothVector I π v) (t : ℝ) :
    π (lieExp (t • X)) (lieDerivative π Y v) =
      Real.exp (c * t) • lieDerivative π Y (π (lieExp (t • X)) v) := by
  have h := lieDerivative_Ad π (lieExp (t • X)) Y (π (lieExp (t • X)) v)
  have hinv : π (lieExp (t • X))⁻¹ (π (lieExp (t • X)) v) = v := by
    simpa using π.apply_inv_apply (g := (lieExp (t • X))⁻¹) (v := v)
  rw [hinv, Ad_lieExp_apply_of_lie_eq_smul (c := c * t)
    (by rw [smul_lie, hY, smul_smul, mul_comm]), (hv.apply _).lieDerivative_smul_left] at h
  exact h.symm

section Pairing

variable {B : W →L[ℝ] V →L[ℝ] F} (hB : ∀ g w v, B (ρ g w) (π g v) = B w v)
include hB

/-- **Infinitesimal invariance.** The derived actions are skew-adjoint for an invariant pairing. -/
theorem apply_lieDerivative_left (X : LeftInvariantDerivation I G) {w : W} {v : V}
    (hw : IsLieSmoothVector I ρ w) (hv : IsLieSmoothVector I π v) :
    B (lieDerivative ρ X w) v = -B w (lieDerivative π X v) := by
  have h := B.hasDerivAt_of_bilinear (fun _ ↦ hw.hasDerivAt_lieDerivative X)
    (fun _ ↦ hv.hasDerivAt_lieDerivative X)
  simp only [hB, zero_smul, lieExp_zero, map_one, one_apply_eq_self] at h
  exact eq_neg_of_add_eq_zero_right (h.unique (hasDerivAt_const _ _))

/-- **Moving an eigenvector of `ad X` across an invariant pairing.** If `⁅X, Y⁆ = c • Y`, then
`B w (π(exp tX) dπ(Y) v) = -exp (c t) • B (dρ(Y) w) (π(exp tX) v)` for smooth `v` and `w`. -/
theorem apply_lieExp_smul_lieDerivative_right {X Y : LeftInvariantDerivation I G} {c : ℝ}
    (hY : ⁅X, Y⁆ = c • Y) {w : W} {v : V} (hw : IsLieSmoothVector I ρ w)
    (hv : IsLieSmoothVector I π v) (t : ℝ) :
    B w (π (lieExp (t • X)) (lieDerivative π Y v)) =
      -(Real.exp (c * t) • B (lieDerivative ρ Y w) (π (lieExp (t • X)) v)) := by
  rw [hv.apply_lieExp_smul_lieDerivative hY, map_smul,
    apply_lieDerivative_left hB Y hw (hv.apply _), smul_neg, neg_neg]

/-- **Coefficients of eigenvectors of `ad X` from those of their sum.** Let `⁅X, Y⁆ = c • Y` and
`⁅X, Y'⁆ = -c • Y'`. For `c t ≠ 0` the coefficient `B w (π(exp tX) dπ(Y) v)` is a combination of
`B w (π(exp tX) dπ(Y + Y') v)` and `B (dρ(Y + Y') w) (π(exp tX) v)`, with coefficients depending
only on `c` and `t`. For a Cartan involution `θ` with `θ X = -X` this applies to `Y' = θ Y`, and
`Y + θ Y` is fixed by `θ`. -/
theorem apply_lieExp_smul_lieDerivative_eq_add {X Y Y' : LeftInvariantDerivation I G} {c t : ℝ}
    (hct : c * t ≠ 0) (hY : ⁅X, Y⁆ = c • Y) (hY' : ⁅X, Y'⁆ = -c • Y') {w : W} {v : V}
    (hw : IsLieSmoothVector I ρ w) (hv : IsLieSmoothVector I π v) :
    B w (π (lieExp (t • X)) (lieDerivative π Y v)) =
      (1 - Real.exp (-(2 * (c * t))))⁻¹ •
          B w (π (lieExp (t • X)) (lieDerivative π (Y + Y') v)) +
        (Real.exp (c * t) - Real.exp (-(c * t)))⁻¹ •
          B (lieDerivative ρ (Y + Y') w) (π (lieExp (t • X)) v) := by
  rw [hv.lieDerivative_add_left, hw.lieDerivative_add_left, map_add, map_add, map_add, add_apply,
    apply_lieExp_smul_lieDerivative_right hB hY hw hv,
    apply_lieExp_smul_lieDerivative_right hB hY' hw hv, neg_mul]
  generalize B (lieDerivative ρ Y w) _ = p
  generalize B (lieDerivative ρ Y' w) _ = q
  have h1 : 1 - Real.exp (-(2 * (c * t))) ≠ 0 := by
    rw [sub_ne_zero, ne_comm, Ne, Real.exp_eq_one_iff]
    simpa using hct
  have h2 : Real.exp (c * t) - Real.exp (-(c * t)) =
      Real.exp (c * t) * (1 - Real.exp (-(2 * (c * t)))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    congr 2
    ring
  have h3 : Real.exp (-(c * t)) = (Real.exp (c * t))⁻¹ := Real.exp_neg _
  have h4 : Real.exp (-(2 * (c * t))) = (Real.exp (c * t))⁻¹ ^ 2 := by
    rw [← h3, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [h2, mul_inv]
  rw [h4] at h1 ⊢
  rw [h3]
  have he := (Real.exp_pos (c * t)).ne'
  generalize Real.exp (c * t) = x at *
  have h5 : 1 - x⁻¹ ^ 2 = (x ^ 2 - 1) / x ^ 2 := by field_simp
  have h6 : x ^ 2 - 1 ≠ 0 := fun h ↦ h1 (by rw [h5, h, zero_div])
  rw [h5]
  match_scalars
  · field_simp
    ring
  · field_simp
    ring

omit hB in
/-- **Superexponential decay of matrix coefficients.** Let `N` be a space of smooth vectors spanned
by the vectors `dπ(Y) v`, with `v ∈ N` and `Y` an eigenvector of `ad X` whose eigenvalue is at most
`-δ < 0`. Then the coefficients `t ↦ B w (π(exp tX) v)`, for `v ∈ N` and smooth `w`, decay
superexponentially. -/
theorem superexponentialDecay_apply_lieExp_smul {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 V]
    [IsScalarTower ℝ 𝕜 V] {π : ContRepresentation 𝕜 G V}
    (hB : ∀ g w v, B (ρ g w) (π g v) = B w v)
    {X : LeftInvariantDerivation I G} {δ : ℝ} (hδ : 0 < δ) {N : Submodule 𝕜 V}
    (hN : N ≤ lieSmoothVectors I π)
    (h : N ≤ Submodule.span 𝕜
      {u | ∃ c ≤ -δ, ∃ Y : LeftInvariantDerivation I G, ⁅X, Y⁆ = c • Y ∧
        ∃ v ∈ N, lieDerivative π Y v = u})
    {w : W} (hw : IsLieSmoothVector I ρ w) {v : V} (hv : v ∈ N) :
    SuperexponentialDecay fun t : ℝ ↦ B w (π (lieExp (t • X)) v) := by
  have hsmooth {v : V} (hv : v ∈ N) := (mem_lieSmoothVectors I π).1 (hN hv)
  refine .intro ((B w).continuous.comp (continuous_iff_continuousAt.2 fun t ↦
    ((hsmooth hv).hasDerivAt_lieExp_smul_orbit X t).continuousAt)) fun c ↦ ?_
  obtain ⟨a, M, hM⟩ := π.exists_norm_apply_lieExp_smul_le X
  -- Each application of `h` improves the exponent by `δ`.
  have key (k : ℕ) : ∀ {w : W}, IsLieSmoothVector I ρ w → ∀ {v : V}, v ∈ N →
      (fun t : ℝ ↦ B w (π (lieExp (t • X)) v)) =O[atTop] fun t ↦ Real.exp ((a - k * δ) * t) := by
    induction k with
    | zero =>
      intro w _ v hv
      refine .of_bound (‖B w‖ * (M * ‖v‖)) ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      refine ((B w).le_opNorm_of_le (hM v (hsmooth hv) t ht)).trans_eq ?_
      rw [Real.norm_eq_abs, Real.abs_exp]
      simp only [Nat.cast_zero, zero_mul, sub_zero]
      ring
    | succ k ih =>
      intro w hw v hv
      have hv' := h hv
      clear hv
      induction hv' using Submodule.closure_induction with
      | zero => simpa using isBigO_zero _ _
      | add u v _ _ hu hv => simpa only [map_add] using hu.add hv
      | smul_mem r _ hu =>
        obtain ⟨c, hc, Y, hY, v, hv, rfl⟩ := hu
        rw [← (hsmooth hv).lieDerivative_smul_right]
        have hrv : r • v ∈ N := N.smul_mem r hv
        simp only [apply_lieExp_smul_lieDerivative_right hB hY hw (hsmooth hrv)]
        refine IsBigO.neg_left ?_
        have h1 : (fun t : ℝ ↦ Real.exp (c * t)) =O[atTop] fun t ↦ Real.exp (-δ * t) := by
          refine .of_bound 1 ?_
          filter_upwards [eventually_ge_atTop 0] with t ht
          rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp, Real.abs_exp, one_mul]
          gcongr
        refine (h1.smul (ih (hw.isLieSmoothVector_lieDerivative Y) hrv)).congr_right fun t ↦ ?_
        rw [smul_eq_mul, ← Real.exp_add]
        congr 1
        push_cast
        ring
  obtain ⟨k, hk⟩ := exists_nat_ge ((a + c) / δ)
  refine (key k hw hv).trans (.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp, Real.abs_exp, one_mul, ← neg_mul]
  rw [div_le_iff₀ hδ] at hk
  gcongr
  linarith

end Pairing

end ContRepresentation
