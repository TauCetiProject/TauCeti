/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Asymptotics.LogRate
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.InnerProductSpace.SingularValues.SpanProjection

/-!
# Slow directions of a tempered sequence of linear maps

Let `B n : E →ₗ[𝕜] F` be injective linear maps between finite-dimensional inner product spaces whose
singular values have exponential rates, `(1 / n) log σᵢ(B n) → rate i`, and suppose that the
sequence is tempered: `‖B (n + 1) v‖` and `‖B n v‖` agree up to factors `C e^{n ε}`, for every
`ε > 0`. For a threshold `t`, consider the span `S_m` of the right singular vectors of `B m` with
rate at most `t`. Vectors of `S_m` are small under `B m`. This file shows that they are small at all
earlier times too, `‖B n v‖ ≤ C e^{n (t + ε)} ‖v‖` for `n ≤ m`, with a constant independent of `m`.
A limit of the `S_m` then gives as many orthonormal vectors of growth rate at most `t` as there are
rates at most `t`. This is the part of Raghunathan's lemma that produces slow vectors.

The proof groups the right singular vectors by their rate. The groups of `B l` and `B (l + 1)` with
different rates `s` and `r` are orthogonal up to `e^{-l (|s - r| - ε)}`. Going back from time `m` to
time `n`, the component of `v ∈ S_m` in the group of rate `s > t` therefore remains below
`e^{-n (1 - θ) (s - t)}`, for every `θ > 0`, with a constant given by a convergent product.

## Main results

* `TauCeti.exists_norm_apply_le_of_mem_spanIndices`: the uniform bound on the `S_m`.
* `TauCeti.exists_orthonormal_forall_norm_apply_le`: the orthonormal family of slow vectors.

## References

* L. Barreira, *Lyapunov Exponents*, Birkhäuser, 2017, Theorem 7.1.2, p. 139. The statement is that
  of Raghunathan's lemma; the proof here replaces its induction on the rates by a recursion in time.
-/

public section

open Module Filter Topology
open scoped InnerProductSpace

namespace TauCeti

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {B : ℕ → E →ₗ[𝕜] F} {rate : Fin (finrank 𝕜 E) → ℝ}

/-- The projection onto the span of the right singular vectors of `B l` whose singular values have
rate exactly `s`. -/
private noncomputable abbrev rateProj (B : ℕ → E →ₗ[𝕜] F) (rate : Fin (finrank 𝕜 E) → ℝ)
    (l : ℕ) (s : ℝ) : E →L[𝕜] E :=
  ((B l).rightSingularBasis.spanIndices {i | rate i = s}).starProjection

/-- The projections onto the groups of right singular vectors with equal rate add up to the
identity. -/
private theorem sum_rateProj_apply (B : ℕ → E →ₗ[𝕜] F) (rate : Fin (finrank 𝕜 E) → ℝ) (l : ℕ)
    (v : E) : ∑ s ∈ Finset.univ.image rate, rateProj B rate l s v = v := by
  classical
  suffices h : ∑ s ∈ Finset.univ.image rate, (rateProj B rate l s).toLinearMap = LinearMap.id by
    simpa using congr($h v)
  refine (B l).rightSingularBasis.toBasis.ext fun j ↦ ?_
  simp [OrthonormalBasis.starProjection_spanIndices_apply_self]

omit [FiniteDimensional 𝕜 E] in
/-- The gaps between the finitely many distinct rates are bounded below. -/
private theorem exists_gap (rate : Fin (finrank 𝕜 E) → ℝ) :
    ∃ g : ℝ, 0 < g ∧ ∀ s ∈ Finset.univ.image rate, ∀ r ∈ Finset.univ.image rate, s ≠ r →
      g ≤ |s - r| := by
  obtain ⟨M, hM⟩ := Finite.exists_le fun p : {p : Fin (finrank 𝕜 E) × Fin (finrank 𝕜 E) //
    rate p.1 ≠ rate p.2} ↦ |rate p.val.1 - rate p.val.2|⁻¹
  refine ⟨(max M 1)⁻¹, by positivity, fun s hs r hr hsr ↦ ?_⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hr
  exact inv_le_of_inv_le₀ (abs_pos.2 (sub_ne_zero.2 hsr))
    ((hM ⟨(i, j), hsr⟩).trans (le_max_left _ _))

/-- One backward step: bounds for the components of `v` along the groups of right singular vectors
of `B (l + 1)`, with weights that decrease in the rate, pass to `B l` up to a factor
`1 + O(e^{-l θ g / 2})`. -/
private theorem norm_rateProj_apply_le_of_succ {K g θ t : ℝ} (hK : 0 ≤ K) (hθ0 : 0 < θ)
    (hθ1 : θ < 1)
    (hgap : ∀ s ∈ Finset.univ.image rate, ∀ r ∈ Finset.univ.image rate, s ≠ r → g ≤ |s - r|)
    {l n : ℕ} (hnl : n ≤ l)
    (hdrift : ∀ s r : ℝ, s ≠ r → ‖rateProj B rate l s ∘L rateProj B rate (l + 1) r‖ ≤
      K * Real.exp (-(l * (|s - r| - θ * g / 2))))
    {R : ℝ} (hR : 0 ≤ R) {v : E}
    (h : ∀ r ∈ Finset.univ.image rate, ‖rateProj B rate (l + 1) r v‖ ≤
      R * Real.exp (-(n * ((1 - θ) * max (r - t) 0))))
    {s : ℝ} (hs : s ∈ Finset.univ.image rate) :
    ‖rateProj B rate l s v‖ ≤
      (1 + (Finset.univ.image rate).card * (K * Real.exp (-(θ * g / 2)) ^ l)) * R *
        Real.exp (-(n * ((1 - θ) * max (s - t) 0))) := by
  set w : ℝ → ℝ := fun r ↦ Real.exp (-(n * ((1 - θ) * max (r - t) 0))) with hw
  set q : ℝ := K * Real.exp (-(θ * g / 2)) ^ l
  have _hq : 0 ≤ q := by positivity
  have hterm (r : ℝ) (hr : r ∈ Finset.univ.image rate) :
      ‖rateProj B rate l s (rateProj B rate (l + 1) r v)‖ ≤
        (if r = s then R * w s else 0) + q * R * w s := by
    split_ifs with hrs
    · subst hrs
      exact (Submodule.norm_starProjection_apply_le _ _).trans
        ((h r hr).trans (le_add_of_nonneg_right (by positivity)))
    · rw [zero_add]
      have hidem : rateProj B rate l s (rateProj B rate (l + 1) r v) =
          (rateProj B rate l s ∘L rateProj B rate (l + 1) r) (rateProj B rate (l + 1) r v) := by
        rw [ContinuousLinearMap.comp_apply, Submodule.starProjection_eq_self_iff.2
          (Submodule.starProjection_apply_mem _ v)]
      have hexp : Real.exp (-(l * (|s - r| - θ * g / 2))) * w r ≤
          Real.exp (-(θ * g / 2)) ^ l * w s := by
        rw [hw, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        have h1 : max (s - t) 0 - max (r - t) 0 ≤ |s - r| := by
          refine (le_abs_self _).trans ((abs_max_sub_max_le_abs _ _ _).trans_eq ?_)
          rw [sub_sub_sub_cancel_right]
        have h2 : (0 : ℝ) ≤ l - n := sub_nonneg.2 (by exact_mod_cast hnl)
        have h3 : 0 ≤ |s - r| - g := sub_nonneg.2 (hgap s hs r hr (Ne.symm hrs))
        have h4 : 0 ≤ 1 - θ := by linarith
        linarith [mul_nonneg (mul_nonneg n.cast_nonneg h4) (sub_nonneg.2 h1),
          mul_nonneg (mul_nonneg h2 h4) (abs_nonneg (s - r)),
          mul_nonneg (mul_nonneg l.cast_nonneg hθ0.le) h3]
      rw [hidem]
      calc _ ≤ K * Real.exp (-(l * (|s - r| - θ * g / 2))) * (R * w r) :=
            ContinuousLinearMap.le_of_opNorm_le_of_le _ (hdrift s r (Ne.symm hrs)) (h r hr)
        _ = K * R * (Real.exp (-(l * (|s - r| - θ * g / 2))) * w r) := by ring
        _ ≤ K * R * (Real.exp (-(θ * g / 2)) ^ l * w s) := by gcongr
        _ = q * R * w s := by ring
  calc ‖rateProj B rate l s v‖
      = ‖∑ r ∈ Finset.univ.image rate, rateProj B rate l s (rateProj B rate (l + 1) r v)‖ := by
        rw [← map_sum, sum_rateProj_apply]
    _ ≤ ∑ r ∈ Finset.univ.image rate, ((if r = s then R * w s else 0) + q * R * w s) :=
        norm_sum_le_of_le _ hterm
    _ = (1 + (Finset.univ.image rate).card * q) * R * w s := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' _ _ _, ite_eq_left hs, Finset.sum_const,
          nsmul_eq_mul]
        ring

variable (hinj : ∀ n, Function.Injective (B n))
  (hσ : ∀ i : Fin (finrank 𝕜 E), Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
    Real.log ((B n).singularValues i)) atTop (𝓝 (rate i)))
  (hstep : ∀ ε > 0, ∃ C : ℝ, ∀ (n : ℕ) (v : E),
    ‖B (n + 1) v‖ ≤ C * Real.exp (n * ε) * ‖B n v‖ ∧
    ‖B n v‖ ≤ C * Real.exp (n * ε) * ‖B (n + 1) v‖)
include hinj hσ hstep

omit hstep in
/-- The bounds for the singular values that express their rates, with one constant. -/
private theorem exists_singularValues_bounds {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin (finrank 𝕜 E)) (n : ℕ),
      (B n).singularValues i ≤ C * Real.exp (n * (rate i + ε)) ∧
      Real.exp (n * (rate i - ε)) ≤ C * (B n).singularValues i :=
  exists_forall_le_mul_exp_of_tendsto (a := fun (i : Fin (finrank 𝕜 E)) n ↦ (B n).singularValues i)
    (fun i n ↦ (B n).injective_iff_forall_lt_finrank_singularValues_pos.mp (hinj n) i i.isLt) hσ hε

/-- **Slow drift of the singular subspaces.** The projections onto the right singular vectors of
`B l` with rate `s` and of `B (l + 1)` with a different rate `r` have a product of norm at most
`K e^{-l (|s - r| - ε)}`. -/
private theorem exists_norm_rateProj_comp_le {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (l : ℕ) (s r : ℝ), s ≠ r →
      ‖rateProj B rate l s ∘L rateProj B rate (l + 1) r‖ ≤
        K * Real.exp (-(l * (|s - r| - ε))) := by
  obtain ⟨C, hC, hσ⟩ := exists_singularValues_bounds hinj hσ (show 0 < ε / 4 by positivity)
  obtain ⟨D₀, hD₀⟩ := hstep (ε / 4) (by positivity)
  set D := max D₀ 1
  have hstep (l : ℕ) (v : E) : ‖B (l + 1) v‖ ≤ D * Real.exp (l * (ε / 4)) * ‖B l v‖ ∧
      ‖B l v‖ ≤ D * Real.exp (l * (ε / 4)) * ‖B (l + 1) v‖ :=
    ⟨(hD₀ l v).1.trans (by gcongr; exact le_max_left _ _),
      (hD₀ l v).2.trans (by gcongr; exact le_max_left _ _)⟩
  refine ⟨D ^ 2 * C ^ 2, by positivity, fun l s r hsr ↦ ?_⟩
  set e := D * Real.exp (l * (ε / 4)) with he
  have he0 : 0 < e := by positivity
  -- The singular values of `B l` and of `B (l + 1)` agree up to the factor `e`.
  have hexp (s r : ℝ) : e * (e * (C * Real.exp (l * (r + ε / 4)))) /
      (C⁻¹ * Real.exp (l * (s - ε / 4))) = D ^ 2 * C ^ 2 * Real.exp (-(l * (s - r - ε))) := by
    rw [show -(l * (s - r - ε)) = l * (ε / 4) + l * (ε / 4) + l * (r + ε / 4) - l * (s - ε / 4) by
      ring, Real.exp_sub, Real.exp_add, Real.exp_add, he]
    field_simp
  rcases lt_or_gt_of_ne hsr with hlt | hlt
  · rw [Submodule.norm_starProjection_comp_starProjection_comm, abs_sub_comm,
      abs_of_pos (sub_pos.2 hlt), ← hexp]
    refine (LinearMap.norm_starProjection_spanIndices_comp_le
      (b := C * Real.exp (l * (s + ε / 4))) (c := e⁻¹ * (C⁻¹ * Real.exp (l * (r - ε / 4))))
      he0.le (by positivity) (by positivity) (fun v ↦ (hstep l v).1) (fun i hir ↦ ?_)
      fun i his ↦ ?_).trans_eq (by field_simp)
    · rw [inv_mul_le_iff₀ he0, inv_mul_le_iff₀ hC, ← show rate i = r from hir]
      exact (hσ i l).2.trans (mul_le_mul_of_nonneg_left
        (LinearMap.singularValues_le_mul_of_norm_apply_le (fun v ↦ (hstep l v).2) i) hC.le)
    · rw [← show rate i = s from his]
      exact (hσ i l).1
  · rw [abs_of_pos (sub_pos.2 hlt), ← hexp]
    refine LinearMap.norm_starProjection_spanIndices_comp_le he0.le (by positivity)
      (by positivity) (fun v ↦ (hstep l v).2) (fun i his ↦ ?_) fun i hir ↦ ?_
    · rw [inv_mul_le_iff₀ hC, ← show rate i = s from his]
      exact (hσ i l).2
    · rw [← show rate i = r from hir]
      exact (LinearMap.singularValues_le_mul_of_norm_apply_le (fun v ↦ (hstep l v).1) i).trans
        (mul_le_mul_of_nonneg_left (hσ i l).1 he0.le)

/-- The components of a vector in the span of the right singular vectors of `B m` with rate at most
`t`, along the groups of right singular vectors of an earlier `B n`, are exponentially small for
the rates above `t`, with a constant that depends neither on `n` nor on `m`. -/
private theorem exists_norm_rateProj_apply_le (t : ℝ) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n m : ℕ, n ≤ m →
      ∀ v ∈ (B m).rightSingularBasis.spanIndices {i | rate i ≤ t},
        ∀ s ∈ Finset.univ.image rate, ‖rateProj B rate n s v‖ ≤
          C * ‖v‖ * Real.exp (-(n * ((1 - θ) * max (s - t) 0))) := by
  obtain ⟨g, hg, hgap⟩ := exists_gap rate
  obtain ⟨K, hK, hdrift⟩ :=
    exists_norm_rateProj_comp_le hinj hσ hstep (show 0 < θ * g / 2 by positivity)
  set κ : ℕ → ℝ := fun l ↦
    (Finset.univ.image rate).card * (K * Real.exp (-(θ * g / 2)) ^ l)
  have hκ0 (l : ℕ) : 0 ≤ κ l := by positivity
  have hκ : Summable κ := ((summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.2 (by linarith [mul_pos hθ0 hg]))).mul_left K).mul_left _
  refine ⟨Real.exp (∑' l, κ l), Real.exp_pos _, fun n m hnm v hv s hs ↦ ?_⟩
  -- Backward recursion from time `m`: the constant at time `l` is `exp (∑_{l ≤ j < m} κ j)`.
  have key (k l : ℕ) (hkl : l + k = m) (hnl : n ≤ l) : ∀ s ∈ Finset.univ.image rate,
      ‖rateProj B rate l s v‖ ≤ Real.exp (∑ j ∈ Finset.Ico l m, κ j) * ‖v‖ *
        Real.exp (-(n * ((1 - θ) * max (s - t) 0))) := by
    induction k generalizing l with
    | zero =>
      intro s _
      obtain rfl : l = m := hkl
      rcases le_or_gt s t with hst | hst
      · simpa [max_eq_right (sub_nonpos.2 hst)] using
          Submodule.norm_starProjection_apply_le _ v
      · have h0 : rateProj B rate l s v = 0 := by
          rw [Submodule.starProjection_apply_eq_zero_iff, OrthonormalBasis.orthogonal_spanIndices]
          refine (B l).rightSingularBasis.spanIndices_mono (t := {i | rate i = s}ᶜ) ?_ hv
          exact fun i (hi : rate i ≤ t) (his : rate i = s) ↦ (his ▸ hi).not_gt hst
        rw [h0, norm_zero]
        positivity
    | succ k ih =>
      intro s hs
      refine (norm_rateProj_apply_le_of_succ hK.le hθ0 hθ1 hgap hnl (hdrift l)
        (R := Real.exp (∑ j ∈ Finset.Ico (l + 1) m, κ j) * ‖v‖) (by positivity)
        (ih (l + 1) (by omega) (by omega)) hs).trans ?_
      rw [Finset.sum_eq_sum_Ico_succ_bot (show l < m by omega), Real.exp_add, ← mul_assoc]
      gcongr
      rw [add_comm]
      exact Real.add_one_le_exp _
  refine (key (m - n) n (by omega) le_rfl s hs).trans ?_
  gcongr
  exact hκ.sum_le_tsum _ fun l _ ↦ hκ0 l

/-- **Uniform growth on the slow singular subspaces.** Let `B n` be injective linear maps between
finite-dimensional inner product spaces such that `(1 / n) log σᵢ(B n) → rate i` for every `i`, and
such that consecutive maps are comparable up to subexponential factors: for every `ε > 0`,
`‖B (n + 1) v‖` and `‖B n v‖` are at most `C e^{n ε}` times one another. Then the vectors in the
span of the right singular vectors of `B m` with rate at most `t` grow at rate at most `t` up to
time `m`: `‖B n v‖ ≤ C e^{n (t + ε)} ‖v‖` for `n ≤ m`, where `C` depends only on `t` and `ε`. -/
theorem exists_norm_apply_le_of_mem_spanIndices (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n m : ℕ, n ≤ m →
      ∀ v ∈ (B m).rightSingularBasis.spanIndices {i | rate i ≤ t},
        ‖B n v‖ ≤ C * Real.exp (n * (t + ε)) * ‖v‖ := by
  obtain ⟨D, hD⟩ := Finite.exists_le fun i ↦ |rate i - t|
  set D' := max D 1
  have hD' : 0 < D' := lt_max_of_lt_right one_pos
  set θ := ε / (2 * (D' + ε)) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := by rw [hθ, div_lt_one (by positivity)]; linarith
  have hθD : θ * D' ≤ ε / 2 := by
    rw [hθ, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  obtain ⟨C₀, hC₀, h₀⟩ := exists_norm_rateProj_apply_le hinj hσ hstep t hθ0 hθ1
  obtain ⟨C, hC, h⟩ := exists_singularValues_bounds hinj hσ (half_pos hε)
  refine ⟨(Finset.univ.image rate).card * (C * C₀) + 1, by positivity, fun n m hnm v hv ↦ ?_⟩
  have hterm (s : ℝ) (hs : s ∈ Finset.univ.image rate) :
      ‖B n (rateProj B rate n s v)‖ ≤ C * C₀ * (Real.exp (n * (t + ε)) * ‖v‖) := by
    have hexp : Real.exp (n * (s + ε / 2)) * Real.exp (-(n * ((1 - θ) * max (s - t) 0))) ≤
        Real.exp (n * (t + ε)) := by
      rw [← Real.exp_add, Real.exp_le_exp, ← sub_eq_add_neg, ← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ n.cast_nonneg
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
      have h1 : max (rate i - t) 0 ≤ D' :=
        max_le ((le_abs_self _).trans ((hD i).trans (le_max_left _ _))) hD'.le
      have h2 := mul_le_mul_of_nonneg_left h1 hθ0.le
      linarith [le_max_left (rate i - t) 0]
    calc ‖B n (rateProj B rate n s v)‖
        ≤ C * Real.exp (n * (s + ε / 2)) * ‖rateProj B rate n s v‖ :=
          (B n).norm_apply_le_of_mem_spanIndices_rightSingularBasis (by positivity)
            (fun i hi ↦ by rw [← show rate i = s from hi]; exact (h i n).1)
            (Submodule.starProjection_apply_mem _ v)
      _ ≤ C * Real.exp (n * (s + ε / 2)) *
          (C₀ * ‖v‖ * Real.exp (-(n * ((1 - θ) * max (s - t) 0)))) := by
          gcongr
          exact h₀ n m hnm v hv s hs
      _ = C * C₀ * ((Real.exp (n * (s + ε / 2)) *
          Real.exp (-(n * ((1 - θ) * max (s - t) 0)))) * ‖v‖) := by ring
      _ ≤ _ := by gcongr
  calc ‖B n v‖ = ‖∑ s ∈ Finset.univ.image rate, B n (rateProj B rate n s v)‖ := by
        rw [← map_sum, sum_rateProj_apply]
    _ ≤ ∑ _s ∈ Finset.univ.image rate, C * C₀ * (Real.exp (n * (t + ε)) * ‖v‖) :=
        norm_sum_le_of_le _ hterm
    _ = (Finset.univ.image rate).card * (C * C₀) * (Real.exp (n * (t + ε)) * ‖v‖) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ _ := by
        rw [mul_assoc _ (Real.exp _)]
        gcongr
        linarith

/-- **Existence of slow directions.** Under the hypotheses of
`TauCeti.exists_norm_apply_le_of_mem_spanIndices` there are as many orthonormal vectors of growth
rate at most `t` as there are singular values of rate at most `t`: an orthonormal family `(wᵢ)`,
indexed by the `i` with `rate i ≤ t`, such that for every `ε > 0` and `i` there is `C` with
`‖B n wᵢ‖ ≤ C e^{n (t + ε)}` for all `n`. -/
theorem exists_orthonormal_forall_norm_apply_le (t : ℝ) :
    ∃ w : {i // rate i ≤ t} → E, Orthonormal 𝕜 w ∧
      ∀ i, ∀ ε > 0, ∃ C : ℝ, ∀ n : ℕ, ‖B n (w i)‖ ≤ C * Real.exp (n * (t + ε)) := by
  have : ProperSpace E := FiniteDimensional.proper 𝕜 E
  -- The right singular vectors of `B m` with rate at most `t` converge along a subsequence.
  let u : ℕ → {i // rate i ≤ t} → E := fun m i ↦ (B m).rightSingularBasis i
  have hu (m : ℕ) : u m ∈ Metric.closedBall (0 : {i // rate i ≤ t} → E) 1 := by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun i ↦ ((B m).rightSingularBasis.norm_eq_one i).le
  obtain ⟨w, -, φ, hφ, hw⟩ := (isCompact_closedBall _ _).tendsto_subseq hu
  have hwi (i) : Tendsto (fun k ↦ u (φ k) i) atTop (𝓝 (w i)) := (tendsto_pi_nhds.1 hw) i
  refine ⟨w, ?_, fun i ε hε ↦ ?_⟩
  · classical
    rw [orthonormal_iff_ite]
    intro i j
    refine tendsto_nhds_unique ((hwi i).inner (hwi j)) (tendsto_const_nhds.congr fun k ↦ ?_)
    exact (orthonormal_iff_ite.1 ((B (φ k)).rightSingularBasis.orthonormal.comp _
      Subtype.val_injective) i j).symm
  · obtain ⟨C, -, hC⟩ := exists_norm_apply_le_of_mem_spanIndices hinj hσ hstep t hε
    refine ⟨C, fun n ↦ ?_⟩
    refine le_of_tendsto ((LinearMap.continuous_of_finiteDimensional (B n)).tendsto _
      |>.comp (hwi i)).norm ?_
    filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop n] with k hk
    simpa [u] using hC n (φ k) hk (u (φ k) i)
      ((B (φ k)).rightSingularBasis.mem_spanIndices_of_mem i.property)

end TauCeti
