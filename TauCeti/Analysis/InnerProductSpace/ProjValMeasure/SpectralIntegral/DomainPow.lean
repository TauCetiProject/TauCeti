/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral
public import TauCeti.LinearAlgebra.LinearPMap.Word
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Natural iterated domains of a spectral integral

Every spectral cutoff for an arbitrary measurable symbol lies in every natural iterated domain.
The finite domains and their intersection are dense, and the intersection is a graph core.
Cutoff iterates equal powers of the truncated bounded integral and satisfy
`‖Aⁿ P_M x‖ ≤ Mⁿ ‖P_M x‖`. The factorial-weighted series
`Σ rⁿ/n! · ‖Aⁿ P_M x‖` is summable, so cutoff vectors are entire.

## References

* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Chapter 4.
-/

public noncomputable section

open Filter Topology

namespace TauCeti.ProjValMeasure

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Applying the spectral integral to a cutoff vector produces another vector fixed by the
same cutoff projection. -/
theorem proj_norm_le_spectralIntegral_proj_norm_le (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) (M : ℝ) (x : H) :
    P.proj {t | ‖f t‖ ≤ M} (measurableSet_le hf.norm measurable_const)
      (P.spectralIntegral f hf
        ⟨P.proj {t | ‖f t‖ ≤ M} (measurableSet_le hf.norm measurable_const) x,
          P.proj_norm_le_mem_spectralIntegral_domain hf M x⟩) =
      P.spectralIntegral f hf
        ⟨P.proj {t | ‖f t‖ ≤ M} (measurableSet_le hf.norm measurable_const) x,
          P.proj_norm_le_mem_spectralIntegral_domain hf M x⟩ := by
  simpa only [P.proj_apply_proj] using
    (P.spectralIntegral_proj_apply hf {t | ‖f t‖ ≤ M}
      (measurableSet_le hf.norm measurable_const)
      ⟨P.proj {t | ‖f t‖ ≤ M} (measurableSet_le hf.norm measurable_const) x,
        P.proj_norm_le_mem_spectralIntegral_domain hf M x⟩).symm

/-- Every spectral cutoff belongs to every natural iterated domain. -/
theorem proj_norm_le_mem_spectralIntegral_domainPow (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) (M : ℝ) (n : ℕ) (x : H) :
    P.proj {t | ‖f t‖ ≤ M} (measurableSet_le hf.norm measurable_const) x ∈
      (P.spectralIntegral f hf).domainPow n := by
  induction n generalizing x with
  | zero => rw [LinearPMap.domainPow_zero]; exact Submodule.mem_top
  | succ n ih =>
    let B : Set X := {t | ‖f t‖ ≤ M}
    have hB : MeasurableSet B := measurableSet_le hf.norm measurable_const
    have hx : P.proj B hB x ∈ (P.spectralIntegral f hf).domain :=
      P.proj_norm_le_mem_spectralIntegral_domain hf M x
    refine LinearPMap.mem_domainPow_succ.mpr ⟨hx, ?_⟩
    have hfix : P.proj B hB (P.spectralIntegral f hf ⟨P.proj B hB x, hx⟩) =
        P.spectralIntegral f hf ⟨P.proj B hB x, hx⟩ := by
      simpa only [B] using P.proj_norm_le_spectralIntegral_proj_norm_le hf M x
    have h : P.proj B hB (P.spectralIntegral f hf ⟨P.proj B hB x, hx⟩) ∈
        (P.spectralIntegral f hf).domainPow n :=
      ih (P.spectralIntegral f hf ⟨P.proj B hB x, hx⟩)
    rw [hfix] at h
    exact h

/-- The intersection of all natural iterated domains is dense. -/
theorem dense_iInf_spectralIntegral_domainPow (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) :
    Dense (((⨅ n : ℕ, (P.spectralIntegral f hf).domainPow n) : Submodule ℂ H) : Set H) := fun x =>
  mem_closure_of_tendsto (P.tendsto_proj_norm_le_apply hf x)
    (Eventually.of_forall fun M : ℝ => (Submodule.mem_iInf _).mpr fun n =>
      P.proj_norm_le_mem_spectralIntegral_domainPow hf M n x)

/-- Every natural iterated domain `D(Aⁿ)` of the spectral integral is dense. -/
theorem dense_spectralIntegral_domainPow (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) (n : ℕ) :
    Dense ((P.spectralIntegral f hf).domainPow n : Set H) :=
  (P.dense_iInf_spectralIntegral_domainPow hf).mono fun _ hx =>
    ((Submodule.mem_iInf _).mp hx) n

/-- The intersection of all natural iterated domains is a core of the spectral integral. -/
theorem spectralIntegral_hasCore_iInf_domainPow (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) :
    (P.spectralIntegral f hf).HasCore (⨅ n : ℕ, (P.spectralIntegral f hf).domainPow n) := by
  apply (P.spectralIntegral_hasCore_iSup_range_proj_norm_le hf).mono
  · refine iSup_le fun n => ?_
    rintro _ ⟨x, rfl⟩
    exact (Submodule.mem_iInf _).mpr fun k =>
      P.proj_norm_le_mem_spectralIntegral_domainPow hf n k x
  · calc
      (⨅ n : ℕ, (P.spectralIntegral f hf).domainPow n) ≤
          (P.spectralIntegral f hf).domainPow 1 := iInf_le _ 1
      _ = (P.spectralIntegral f hf).domain := LinearPMap.domainPow_one _

/-- A spectral cutoff belongs to the word domain of every repeated spectral-integral word. -/
theorem proj_norm_le_mem_spectralIntegral_wordDomain_replicate (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) (M : ℝ) (n : ℕ) (x : H) :
    P.proj {t | ‖f t‖ ≤ M} (measurableSet_le hf.norm measurable_const) x ∈
      LinearPMap.wordDomain (fun _ : Unit ↦ P.spectralIntegral f hf)
        (List.replicate n ()) := by
  rw [LinearPMap.wordDomain_replicate]
  exact P.proj_norm_le_mem_spectralIntegral_domainPow hf M n x

/-- On a cutoff vector `P_M x`, the repeated spectral-integral word agrees with the `n`-th
power of the truncated bounded integral. -/
theorem applyWord_replicate_proj_norm_le_eq_some_pow_integral_truncate
    (P : ProjValMeasure X H) {f : X → ℂ} (hf : Measurable f) (M : ℝ) (n : ℕ) (x : H) :
    LinearPMap.applyWord (fun _ : Unit ↦ P.spectralIntegral f hf) (List.replicate n ())
      (P.proj {t | ‖f t‖ ≤ M} (measurableSet_le hf.norm measurable_const) x) =
      some ((P.integral (BoundedBorelFunction.truncate f hf M) ^ n)
        (P.proj {t | ‖f t‖ ≤ M} (measurableSet_le hf.norm measurable_const) x)) := by
  let A := P.spectralIntegral f hf
  let B := P.integral (BoundedBorelFunction.truncate f hf M)
  let C : Set X := {t | ‖f t‖ ≤ M}
  have hC : MeasurableSet C := measurableSet_le hf.norm measurable_const
  induction n generalizing x with
  | zero =>
    simp only [List.replicate_zero, LinearPMap.applyWord_nil, pow_zero, one_apply_eq_self]
  | succ n ih =>
    let y := A ⟨P.proj C hC x, P.proj_norm_le_mem_spectralIntegral_domain hf M x⟩
    have hfix : P.proj C hC y = y := by
      simpa only [A, C, y] using P.proj_norm_le_spectralIntegral_proj_norm_le hf M x
    have hBproj : B (P.proj C hC x) = B x := by
      simp only [B, C]
      rw [P.integral_proj_apply, BoundedBorelFunction.indicator_norm_le_truncate]
    have hact : y = B (P.proj C hC x) :=
      (P.spectralIntegral_proj_norm_le_eq_integral_truncate hf M x).trans hBproj.symm
    rw [List.replicate_succ', LinearPMap.applyWord_append,
      LinearPMap.applyWord_singleton, dite_eq_left
        (P.proj_norm_le_mem_spectralIntegral_domain hf M x), Option.bind_some]
    have hword := ih y
    rw [hfix] at hword
    exact hword.trans (congrArg some <| by rw [hact, pow_succ, mul_apply_eq_comp])

/-- The cutoff iterate satisfies `‖Aⁿ P_M x‖ ≤ Mⁿ ‖P_M x‖`. -/
theorem norm_wordPMap_replicate_proj_norm_le (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) {M : ℝ} (n : ℕ) (x : H) :
    ‖LinearPMap.wordPMap (fun _ : Unit ↦ P.spectralIntegral f hf) (List.replicate n ())
      ⟨P.proj {t | ‖f t‖ ≤ M} (measurableSet_le hf.norm measurable_const) x,
        by rw [LinearPMap.domain_wordPMap]
           exact P.proj_norm_le_mem_spectralIntegral_wordDomain_replicate hf M n x⟩‖ ≤
      M ^ n * ‖P.proj {t | ‖f t‖ ≤ M} (measurableSet_le hf.norm measurable_const) x‖ := by
  have hvalue : LinearPMap.wordPMap
      (fun _ : Unit ↦ P.spectralIntegral f hf) (List.replicate n ())
        ⟨P.proj {t | ‖f t‖ ≤ M} (measurableSet_le hf.norm measurable_const) x,
          by rw [LinearPMap.domain_wordPMap]
             exact P.proj_norm_le_mem_spectralIntegral_wordDomain_replicate hf M n x⟩ =
      (P.integral (BoundedBorelFunction.truncate f hf M) ^ n)
        (P.proj {t | ‖f t‖ ≤ M} (measurableSet_le hf.norm measurable_const) x) :=
    Option.some.inj ((LinearPMap.applyWord_eq_some_wordPMap _ _ _).symm.trans
      (P.applyWord_replicate_proj_norm_le_eq_some_pow_integral_truncate hf M n x))
  rw [hvalue]
  by_cases hM : 0 ≤ M
  · let B := P.integral (BoundedBorelFunction.truncate f hf M)
    have hB : ‖B‖ ≤ M := P.norm_integral_le hM
      ((BoundedBorelFunction.norm_le hM).mp (BoundedBorelFunction.norm_truncate_le hf hM))
    have hpow (k : ℕ) : ∀ z : H, ‖(B ^ k) z‖ ≤ M ^ k * ‖z‖ := by
      induction k with
      | zero =>
        intro z
        simpa only [pow_zero, one_apply_eq_self, one_mul] using le_refl ‖z‖
      | succ k ih =>
        intro z
        calc
          ‖(B ^ (k + 1)) z‖ = ‖(B ^ k) (B z)‖ := by rw [pow_succ, mul_apply_eq_comp]
          _ ≤ M ^ k * ‖B z‖ := ih (B z)
          _ ≤ M ^ k * (M * ‖z‖) := mul_le_mul_of_nonneg_left
            ((B.le_opNorm z).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg z)))
            (pow_nonneg hM k)
          _ = M ^ (k + 1) * ‖z‖ := by rw [pow_succ, mul_assoc]
    exact hpow n _
  · have hC : {t : X | ‖f t‖ ≤ M} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun ht => hM ((norm_nonneg (f t)).trans ht)
    simp [hC, P.proj_empty]

/-- The scalar norm series of cutoff iterates is summable for every real radius `r`. -/
theorem summable_norm_wordPMap_replicate_proj_norm_le (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) {M r : ℝ} (x : H) :
    Summable fun n : ℕ => (r ^ n / (n.factorial : ℝ)) *
      ‖LinearPMap.wordPMap (fun _ : Unit ↦ P.spectralIntegral f hf) (List.replicate n ())
        ⟨P.proj {t | ‖f t‖ ≤ M} (measurableSet_le hf.norm measurable_const) x,
          by rw [LinearPMap.domain_wordPMap]
             exact P.proj_norm_le_mem_spectralIntegral_wordDomain_replicate hf M n x⟩‖ := by
  let z := P.proj {t | ‖f t‖ ≤ M} (measurableSet_le hf.norm measurable_const) x
  have hs : Summable fun n : ℕ =>
      ((n.factorial : ℝ)⁻¹ * (|r| * |M|) ^ n) * ‖z‖ := by
    simpa only [smul_eq_mul] using
      ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (|r| * |M|)).summable.mul_right ‖z‖)
  apply hs.of_norm_bounded
  intro n
  rw [norm_mul, norm_div, norm_pow, Real.norm_eq_abs r,
    Real.norm_of_nonneg (Nat.cast_nonneg _), norm_norm]
  have hn : ‖LinearPMap.wordPMap (fun _ : Unit ↦ P.spectralIntegral f hf)
      (List.replicate n ())
      ⟨z, by rw [LinearPMap.domain_wordPMap]
             exact P.proj_norm_le_mem_spectralIntegral_wordDomain_replicate hf M n x⟩‖ ≤
      |M| ^ n * ‖z‖ :=
    (P.norm_wordPMap_replicate_proj_norm_le hf n x).trans
      (mul_le_mul_of_nonneg_right
        (by simpa only [abs_pow] using le_abs_self (M ^ n)) (norm_nonneg z))
  calc
    _ ≤ (|r| ^ n / (n.factorial : ℝ)) * (|M| ^ n * ‖z‖) :=
      mul_le_mul_of_nonneg_left hn
        (div_nonneg (pow_nonneg (abs_nonneg r) n) (Nat.cast_nonneg _))
    _ = ((n.factorial : ℝ)⁻¹ * (|r| * |M|) ^ n) * ‖z‖ := by
      rw [div_eq_mul_inv, mul_pow]; ring

end TauCeti.ProjValMeasure
