/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Transform.OperatorField.PaleyWalsh
public import TauCeti.Probability.Martingale.PaleyWalsh.FiniteFiltration
import TauCeti.Analysis.Normed.Module.UMD.Burkholder.LowerBound
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Sharp lower bounds for operator martingale transforms

For `p > 1`, every coefficient below `max p (Real.conjExponent p) - 1` fails for
deterministic rank-one contractions between any two nonzero real or complex Banach
spaces. The input is a finite-range martingale on a uniform finite Boolean cube,
zero before time zero and stopped after a finite horizon. In particular these tests
establish optimality of the universal Hilbert-space operator-transform coefficient.

The rank-one map is `φ.smulRight y`, with `‖φ‖ = ‖y‖ = 1`, and its difference
coefficients are scalar phases times that same map. Thus the counterexamples already
use deterministic operators of norm one, which are predictable for every filtration.
No Hilbert structure is needed for this lower bound, and the target need not be complete.

The scalar obstruction is `UMD.CubeBound.max_conjExponent_sub_one_le`. Hahn–Banach
provides a norming functional on a unit vector of the input space, so the scalar test
is realized isometrically on lines in the two fibres.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§4.2 and 4.5, pp. 291 and 344–347.
* D. L. Burkholder, *Boundary value problems and sharp inequalities for martingale
  transforms*, Ann. Probab. 12 (1984), §§14–15.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti

/-- Every coefficient smaller than the Hilbert subordination constant fails for
deterministic rank-one operator contractions on a finite uniform cube. The source
martingale has finite range at each time, starts at zero and is stopped at the
displayed horizon. The rank-one operator and each of its phase multiples have norm one.
The two fibres may be any nonzero real or complex normed spaces; only the source
needs to be complete. -/
theorem exists_mul_eLpNorm_lt_martingaleTransform_of_lt_max_conjExponent_sub_one
    (𝕜 H K : Type*) [RCLike 𝕜]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H] [NormedSpace ℝ H]
    [CompleteSpace H] [Nontrivial H]
    [NormedAddCommGroup K] [NormedSpace 𝕜 K] [Nontrivial K]
    {p : ℝ} (hp : 1 < p) {C : ℝ≥0} (hC : (C : ℝ) < max p (Real.conjExponent p) - 1) :
    ∃ (n : ℕ) (φ : StrongDual 𝕜 H) (y : K) (c : ℤ → 𝕜)
      (f : ℤ → (Fin n → Bool) → H)
      (F : Filtration ℤ (inferInstance : MeasurableSpace (Fin n → Bool))),
      ‖φ‖ = 1 ∧ ‖y‖ = 1 ∧ (∀ j, ‖c j‖ = 1) ∧
      Martingale f F (uniformOn Set.univ) ∧
      (∀ j, (Set.range (f j)).Finite) ∧
      (∀ j ≤ 0, f j = 0) ∧ (∀ j, (n : ℤ) ≤ j → f j = f n) ∧
      C * eLpNorm (f n) (.ofReal p) (uniformOn Set.univ) <
        eLpNorm (martingaleTransform (fun _ ↦ φ.smulRight y)
          (fun j _ ↦ c j • φ.smulRight y) 0 f n) (.ofReal p) (uniformOn Set.univ) := by
  let : NormedSpace ℝ K := NormedSpace.restrictScalars ℝ 𝕜 K
  have hnot : ¬ UMD.CubeBound 𝕜 𝕜 (.ofReal p) C :=
    fun h ↦ (not_le_of_gt hC) (h.max_conjExponent_sub_one_le hp)
  rw [UMD.cubeBound_iff] at hnot
  push Not at hnot
  obtain ⟨n, a, d, hd, hlt⟩ := hnot
  obtain ⟨x, hx⟩ := exists_norm_eq H (zero_le_one : (0 : ℝ) ≤ 1)
  obtain ⟨y, hy⟩ := exists_norm_eq K (zero_le_one : (0 : ℝ) ≤ 1)
  obtain ⟨φ, hφ, hφx⟩ := exists_dual_vector 𝕜 x (by simp [hx])
  have hφx' : φ x = 1 := by simpa only [hx, RCLike.ofReal_one] using hφx
  let A := LinearIsometry.toSpanSingleton 𝕜 H hx
  let B := LinearIsometry.toSpanSingleton 𝕜 K hy
  let v (k : ℕ) (e : Fin k → Bool) := A (a k e)
  let w (k : ℕ) (e : Fin k → Bool) := B (d k • a k e)
  let r := finiteWordBits n
  let hr : ∀ k, Measurable (r k) := fun _ ↦ .of_discrete
  let f (j : ℤ) := paleyWalshProcess r (0 : H) v (min j.toNat n : ℕ)
  let c (j : ℤ) := d (j.toNat - 1)
  have hf := (martingale_paleyWalshProcess_min hr (iIndepFun_finiteWordBits n)
    (fun _ hk ↦ uniformOn_finiteWordBits_preimage_singleton hk) (0 : H) v).comp
      (fun _ _ h ↦ Int.toNat_le_toNat h)
  refine ⟨n, φ, y, c, f, _, hφ, hy, fun j ↦ hd _, hf,
    fun j ↦ finite_range_paleyWalshProcess r 0 v _, ?_, ?_, ?_⟩
  · intro j hj
    ext ω
    simp only [f, Int.toNat_eq_zero.mpr hj, Nat.zero_min, Nat.cast_zero, Pi.zero_apply]
    exact paleyWalshProcess_of_nonpos le_rfl ω
  · intro j hj
    simp only [f, Int.toNat_natCast, Nat.min_self,
      Nat.min_eq_right (by omega : n ≤ j.toNat)]
  · have hT : martingaleTransform (fun _ ↦ φ.smulRight y)
        (fun j _ ↦ c j • φ.smulRight y) 0 f n = paleyWalshProcess r 0 w n := by
      rw [martingaleTransform_paleyWalshProcess_min]
      simp [v, w, c, A, B, hφx', smul_smul, mul_comm]
    have hlaw := map_bitPrefix_eq_uniformOn_of_measure_preimage_singleton hr
      (measure_bitPrefix_preimage_singleton (iIndepFun_finiteWordBits n)
        (fun _ hk ↦ uniformOn_finiteWordBits_preimage_singleton hk) (N := n) le_rfl)
    rw [hT]
    simp only [f, Int.toNat_natCast, Nat.min_self]
    rw [eLpNorm_paleyWalshProcess_eq_cube 0 v n (.ofReal p) .of_discrete hlaw,
      eLpNorm_paleyWalshProcess_eq_cube 0 w n (.ofReal p) .of_discrete hlaw]
    have hleft := A.eLpNorm_comp (paleyWalshCube 0 a n) (.ofReal p) (uniformOn Set.univ)
    have hright := B.eLpNorm_comp (paleyWalshCube 0 (fun k e ↦ d k • a k e) n)
      (.ofReal p) (uniformOn Set.univ)
    simp only [map_paleyWalshCube, map_zero] at hleft hright
    rwa [hleft, hright]

end TauCeti
