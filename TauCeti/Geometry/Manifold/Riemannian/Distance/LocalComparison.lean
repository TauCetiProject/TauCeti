/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.PathELength

/-!
# Distance comparison from a local differential bound

An almost minimizing curve stays in a controlled ball when the distance from the
center to its start, plus the distance to its endpoint, is less than the ball radius.
A differential bound on that ball then controls the distance between the images
of the endpoints.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Lemma 3.15.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Bundle Manifold Set
open scoped ContDiff ENNReal Manifold NNReal

namespace TauCeti.Manifold

variable {E F H K M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace K N]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-- A curve beginning at `x` stays in the ball about `p` when the sum of its length and
the distance from `p` to `x` is smaller than the radius. -/
theorem riemannianEDist_lt_of_add_pathELength_lt {γ : ℝ → M} {p x : M} {r : ℝ≥0∞}
    (hγ : CMDiff[Icc 0 1] 1 γ) (hγ0 : γ 0 = x)
    (hlen : riemannianEDist I p x + pathELength I γ 0 1 < r)
    {t : ℝ} (ht : t ∈ Icc 0 1) : riemannianEDist I p (γ t) < r := by
  have hpref := riemannianEDist_le_pathELength
    (hγ.mono (Icc_subset_Icc le_rfl ht.2)) hγ0 rfl ht.1
  exact (riemannianEDist_triangle (y := x)).trans_lt <|
    (add_le_add_right (hpref.trans (pathELength_mono le_rfl ht.2)) _).trans_lt hlen

/-- A differential bound on an intrinsic ball controls distance between two points if the
ball has room for an almost minimizing path between them. -/
theorem riemannianEDist_le_mul_of_norm_mfderiv_le_on_ball {f : M → N}
    (hf : ContMDiff I J 1 f) {C : ℝ≥0} {p x y : M} {r : ℝ≥0∞}
    (hball : riemannianEDist I p x + riemannianEDist I x y < r)
    (hbound : ∀ z : M, riemannianEDist I p z < r → ∀ v : TangentSpace I z,
      ‖mfderiv I J f z v‖ ≤ C * ‖v‖) :
    riemannianEDist J (f x) (f y) ≤ C * riemannianEDist I x y := by
  let d := riemannianEDist I p x
  have hd : d ≠ ⊤ := ((le_add_right le_rfl).trans_lt hball).ne_top
  have hcancel : AddLECancellable d := WithTop.addLECancellable_of_ne_top hd
  have hroom := hcancel.lt_tsub_of_add_lt_left hball
  have hpath {L : ℝ≥0∞} (hL : riemannianEDist I x y < L) (hLe : L ≤ r - d) :
      ∃ ℓ < L, riemannianEDist J (f x) (f y) ≤ C * ℓ := by
    obtain ⟨γ, h0, h1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hL
    have hinside (t : ℝ) (ht : t ∈ Icc 0 1) : riemannianEDist I p (γ t) < r :=
      riemannianEDist_lt_of_add_pathELength_lt hγ h0
        (hcancel.lt_tsub_iff_left.mp (hlen.trans_le hLe)) ht
    have himage := riemannianEDist_le_pathELength (hf.comp_contMDiffOn hγ)
      (congrArg f h0) (congrArg f h1) zero_le_one
    have hline := pathELength_comp_le_mul_of_norm_mfderiv_le
      ((hγ.mdifferentiableOn one_ne_zero).mono Ioo_subset_Icc_self)
      (fun t _ ↦ (hf (γ t)).mdifferentiableAt one_ne_zero)
      (fun t ht ↦ hbound (γ t) (hinside t (Ioo_subset_Icc_self ht)) _)
    exact ⟨_, hlen, himage.trans hline⟩
  by_cases hC : C = 0
  · obtain ⟨_, _, h⟩ := hpath hroom le_rfl
    simpa only [hC, ENNReal.coe_zero, zero_mul] using h
  rw [← ENNReal.div_le_iff' (ENNReal.coe_ne_zero.2 hC) ENNReal.coe_ne_top]
  by_contra! hlt
  obtain ⟨ℓ, hℓ, h⟩ := hpath (lt_min hroom hlt) (min_le_left _ _)
  exact (hℓ.trans_le (min_le_right _ _)).not_ge <|
    (ENNReal.div_le_iff' (ENNReal.coe_ne_zero.2 hC) ENNReal.coe_ne_top).2 h

end TauCeti.Manifold
