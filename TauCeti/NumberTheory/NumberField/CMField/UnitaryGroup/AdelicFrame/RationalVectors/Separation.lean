/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RationalVectors
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Data
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ArchimedeanCoordinates
import TauCeti.NumberTheory.NumberField.CMType.Reflex.Basic
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.FractionalIdeal
import TauCeti.RingTheory.DedekindDomain.Different.Basic

/-!
# Separation of integral rational vectors

Let `W` be Weil data for a CM type `Φ` of a CM field `E`, with `j` and the idele `α` satisfying
`j α (star α) Ô = 𝔇⁻¹` (`TauCeti.WeilData.spanSingleton_mul_toFractionalIdeal`), and let `U` be a
definite framed hermitian space of rank `n`, with frame `x = (x_∞, x_f)`. For `γ ∈ E^n` write
`u = x⁻¹ γ` for its coordinates (`FramedHermitianSpace.rationalVectors`).

* `TauCeti.WeilData.exists_intCast_eq_sum_norm_rationalVectors_sq`: if `α⁻¹ u_f ∈ Ô^n` and
  `c ∈ 𝓞 E`, then `-2 Σ_w Im Φ_w(j) Im Φ_w(c) Σ_i |u_{i,w}|²` is an integer. It is the trace of
  `j c γ* J γ`, and `γ* J γ = u_f* u_f` lies in `α (star α) Ô`.
* `TauCeti.WeilData.inv_two_mul_le_sum_norm_rationalVectors_sub_sq`: if moreover
  `0 < Im Φ_w(c) ≤ M` at every infinite place, two distinct such vectors have archimedean
  coordinates at weighted squared distance at least `1 / (2 M)`.

These are the lattice inputs of the uniform bound for the theta values of the vacuum in
`ShortGRH/ThetaLiftChainsAndTheSeesawIdentity` §1.4 (a).

## Provenance

Adapted from `New.Parameters.exists_intCast_eq_norm_archCoords_sq` and
`New.Parameters.one_le_norm_archCoords_sub` in
`src/New/UpperBound/Kernels/JetConjugatesAndBounds.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There `c = (1 + √-d) / 2` for the fixed
imaginary quadratic subfield; here `c` is any integer with positive imaginary parts, for any Weil
data.
-/

public section

open NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix ComplexConjugate
open scoped NumberField.AdeleRing nonZeroDivisors

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n]

omit [IsCMField E] in
/-- The sum over a CM type is the sum over the infinite places. -/
private theorem typeTrace_eq_sum (a : E) : Φ.typeTrace a = ∑ w, Φ.embedding w a := by
  rw [CMType.typeTrace_apply, ← finsum_set_coe_eq_finsum_mem]
  change ∑ᶠ φ : Φ, (φ : E →+* ℂ) a = _
  rw [← finsum_comp_equiv Φ.equivInfinitePlace.symm, finsum_eq_sum_of_fintype]
  simp only [CMType.coe_equivInfinitePlace_symm_apply]

variable (U : FramedHermitianSpace E (1 : n → ℤˣ))

/-- **Integrality of the archimedean norms of `α`-integral rational vectors.** Let `U` be a
definite framed hermitian space and `γ ∈ E^n` such that the finite coordinates `x_f⁻¹ γ` lie in
`α Ô^n`. For `c ∈ 𝓞 E`, the real number
`-2 Σ_w Im Φ_w(j) Im Φ_w(c) Σ_i |(x_∞⁻¹ γ)_{i,w}|²` is an integer: it is the trace of `j c γ* J γ`,
which lies in the inverse different. -/
theorem exists_intCast_eq_sum_norm_rationalVectors_sq {γ : n → E}
    (hγ : ∀ i, W.α⁻¹ • (U.rationalVectors γ).2 i ∈ integralAdeles (𝓞 E) E) (c : 𝓞 E) :
    ∃ m : ℤ, (m : ℝ) = -2 * ∑ w, w W.j * (Φ.embedding w c).im *
      ∑ i, ‖(U.rationalVectors γ).1 i w‖ ^ 2 := by
  set h : E := star γ ⬝ᵥ U.gram *ᵥ γ
  -- `h` lies in the ideal of `α (star α)`.
  have hfin : algebraMap E 𝔸ᶠ[E] h =
      star (U.rationalVectors γ).2 ⬝ᵥ (U.rationalVectors γ).2 := by
    rw [U.rationalVectors_apply]
    exact U.algebraMap_finiteAdele_star_dotProduct_gram_mulVec γ γ
  have hmem : h ∈ (toFractionalIdeal (star W.α * W.α) : FractionalIdeal (𝓞 E)⁰ E) := by
    rw [← algebraMap_mem_finiteAdelicIdeal_iff, hfin, map_mul]
    refine Submodule.sum_mem _ fun i _ ↦ mul_mem_finiteAdelicIdeal ?_ ?_
    · rw [mem_finiteAdelicIdeal_iff (star W.α) rfl, ← IsCMField.star_mem_integralAdeles_iff]
      simpa [star_mul, mul_comm, Units.smul_def, smul_eq_mul] using hγ i
    · rw [mem_finiteAdelicIdeal_iff W.α rfl]
      simpa [Units.smul_def, smul_eq_mul] using hγ i
  have hdual : W.j * (c * h) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E) := by
    rw [← W.spanSingleton_mul_toFractionalIdeal, mul_comm W.α]
    refine FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) ?_
    have := Submodule.smul_mem _ c hmem
    rw [Algebra.smul_def] at this
    exact this
  obtain ⟨m, hm⟩ := FractionalIdeal.trace_mem_range_of_mem_dual_one hdual
  refine ⟨m, ?_⟩
  -- The trace is `2 Re Σ_w Φ_w(j c h)`, and `Φ_w(h) = Σ_i |(x_∞⁻¹ γ)_{i,w}|²`.
  have hinf (w : InfinitePlace E) : Φ.embedding w h =
      ∑ i, ((‖(U.rationalVectors γ).1 i w‖ ^ 2 : ℝ) : ℂ) := by
    let ev : InfiniteAdeleRing E →+* w.Completion := Pi.evalRingHom _ w
    have hev (a : InfiniteAdeleRing E) : ev a = a w := rfl
    have H := U.algebraMap_star_dotProduct_gram_mulVec γ γ
    simp only [Pi.one_apply, Units.val_one, Int.cast_one, diagonal_one, one_mulVec] at H
    have H' : Φ.completionEmbedding w (ev (algebraMap E (InfiniteAdeleRing E) h)) =
        Φ.embedding w h :=
      Φ.completionEmbedding_algebraMap w h
    rw [← H', H, U.rationalVectors_apply, dotProduct, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_mul, hev, hev, Pi.star_apply, CMType.completionEmbedding_star_apply,
      Complex.conj_mul', CMType.norm_completionEmbedding]
    push_cast
    rfl
  have htr := CMType.algebraMap_trace_eq_two_mul_re_typeTrace Φ (W.j * (c * h))
  rw [← hm, typeTrace_eq_sum] at htr
  rw [show ((m : ℤ) : ℝ) = algebraMap ℚ ℝ (algebraMap ℤ ℚ m) by simp, htr, Complex.re_sum,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [map_mul, map_mul, hinf, ← Complex.ofReal_sum, Complex.mul_re, Complex.mul_re,
    W.re_embedding_j, W.im_embedding_j]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_mul,
    Complex.mul_im]
  ring

/-- **Separation of `α`-integral rational vectors.** Let `U` be a definite framed hermitian space,
`γ ≠ δ` in `E^n` with finite coordinates in `α Ô^n`, and `c ∈ 𝓞 E` with
`0 < Im Φ_w(c) ≤ M` at every infinite place `w`. Then the archimedean coordinates of `γ` and `δ`
are apart: `Σ_w Im Φ_w(j) Σ_i |(x_∞⁻¹ γ)_{i,w} - (x_∞⁻¹ δ)_{i,w}|² ≥ 1 / (2 M)`. -/
theorem inv_two_mul_le_sum_norm_rationalVectors_sub_sq {γ δ : n → E}
    (hγ : ∀ i, W.α⁻¹ • (U.rationalVectors γ).2 i ∈ integralAdeles (𝓞 E) E)
    (hδ : ∀ i, W.α⁻¹ • (U.rationalVectors δ).2 i ∈ integralAdeles (𝓞 E) E) (hne : γ ≠ δ)
    {c : 𝓞 E} {M : ℝ} (hc : ∀ w, 0 < (Φ.embedding w c).im)
    (hM : ∀ w, (Φ.embedding w c).im ≤ M) :
    (2 * M)⁻¹ ≤ ∑ w, w W.j *
      ∑ i, ‖(U.rationalVectors γ).1 i w - (U.rationalVectors δ).1 i w‖ ^ 2 := by
  have hsub : ∀ i, W.α⁻¹ • (U.rationalVectors (γ - δ)).2 i ∈ integralAdeles (𝓞 E) E := by
    intro i
    simpa [map_sub, smul_sub] using sub_mem (hγ i) (hδ i)
  obtain ⟨m, hm⟩ := W.exists_intCast_eq_sum_norm_rationalVectors_sq U hsub c
  simp only [map_sub, Prod.fst_sub, Pi.sub_apply] at hm
  set S : InfinitePlace E → ℝ := fun w ↦
    ∑ i, ‖(U.rationalVectors γ).1 i w - (U.rationalVectors δ).1 i w‖ ^ 2
  -- Some archimedean coordinate of `γ - δ` is nonzero.
  change (m : ℝ) = -2 * ∑ w, w W.j * (Φ.embedding w c).im * S w at hm
  obtain ⟨w₀, hw₀⟩ : ∃ w, 0 < S w := by
    have hpos := pow_pos (U.vectorLength_pos (sub_ne_zero.mpr hne)) 2
    rw [U.vectorLength_sq_eq_sum_norm_archCoordsAt_sq] at hpos
    obtain ⟨w, -, hw⟩ := (Finset.sum_pos_iff_of_nonneg fun w _ ↦ sq_nonneg _).1 hpos
    refine ⟨w, hw.trans_eq ?_⟩
    simp only [S, EuclideanSpace.norm_sq_eq, U.archCoordsAt_apply, U.archCoords_sub, PiLp.sub_apply,
      U.archCoords_apply, ← map_sub, InfinitePlace.Completion.norm_extensionEmbedding,
      U.rationalVectors_apply]
  have hT : 0 < ∑ w, w W.j * (Φ.embedding w c).im * S w :=
    Finset.sum_pos' (fun w _ ↦ by have := W.apply_j_pos w; have := hc w; positivity)
      ⟨w₀, Finset.mem_univ _, by have := W.apply_j_pos w₀; have := hc w₀; positivity⟩
  have hm1 : (m : ℝ) ≤ -1 := by
    have h₁ : (m : ℝ) < 0 := by rw [hm]; linarith
    have h₂ : m < 0 := by exact_mod_cast h₁
    have h₃ : m ≤ -1 := by omega
    exact_mod_cast h₃
  have hM0 : 0 < M := (hc w₀).trans_le (hM w₀)
  rw [inv_le_iff_one_le_mul₀' (by positivity)]
  calc (1 : ℝ) ≤ 2 * ∑ w, w W.j * (Φ.embedding w c).im * S w := by linarith
    _ ≤ 2 * M * ∑ w, w W.j * S w := by
      rw [mul_assoc]
      gcongr 2 * ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun w _ ↦ ?_
      have := W.apply_j_pos w
      have : 0 ≤ S w := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      calc w W.j * (Φ.embedding w c).im * S w = (Φ.embedding w c).im * (w W.j * S w) := by ring
        _ ≤ M * (w W.j * S w) := by gcongr; exact hM w

end TauCeti.WeilData
