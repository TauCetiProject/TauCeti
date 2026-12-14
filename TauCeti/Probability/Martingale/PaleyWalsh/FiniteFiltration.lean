/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.PaleyWalsh.Basic
public import TauCeti.MeasureTheory.Measure.DyadicLevel
public import TauCeti.Probability.Process.Filtration.Comp
public import TauCeti.Probability.Martingale.Transform.Basic
public import TauCeti.Probability.Martingale.Difference.Finite
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Finite fair-bit filtrations

Finite independent fair bits suffice to construct a stopped Paley–Walsh martingale.
No infinite fair-bit sequence is required on the original probability space. Its prefix
sigma-algebras through the horizon are dyadic levels. In particular these results apply on
the finite uniform Boolean cube, where finite-dimensional interpolation of martingale
transforms can be used. Conditional averaging uses
`TauCeti.condExp_comap_bitPrefix_succ_ae_eq` for each of the finitely many splits.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§3.6 and 4.2.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {r : ℕ → Ω → Bool}

/-- The coordinates before the horizon of a uniform Boolean word are independent. -/
theorem iIndepFun_finiteWordBits (n : ℕ) :
    iIndepFun (fun i : Fin n ↦ finiteWordBits n i)
      (uniformOn (univ : Set (Fin n → Bool))) := by
  have hrval (i : Fin n) : finiteWordBits n i = Function.eval i :=
    funext fun ω ↦ finiteWordBits_apply i.isLt ω
  simp_rw [hrval, Probability.uniformOn_univ_pi]
  exact iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)

/-- Each coordinate before the horizon of a uniform Boolean word is fair. -/
theorem uniformOn_finiteWordBits_preimage_singleton {n k : ℕ} (hk : k < n) (b : Bool) :
    uniformOn (univ : Set (Fin n → Bool)) (finiteWordBits n k ⁻¹' {b}) = 2⁻¹ := by
  have hrval : finiteWordBits n k = Function.eval (⟨k, hk⟩ : Fin n) :=
    funext fun ω ↦ finiteWordBits_apply hk ω
  rw [hrval, Probability.uniformOn_univ_pi,
    (measurePreserving_eval (fun _ : Fin n ↦ uniformOn (univ : Set Bool))
      ⟨k, hk⟩).measure_preimage (measurableSet_singleton b).nullMeasurableSet, uniformOn_univ]
  simp

/-- A uniformly distributed bit prefix generates a dyadic level, with its prefix fibers
as the equal-mass cells. -/
theorem dyadicLevel_comap_bitPrefix (j : ℕ)
    (hmass : ∀ e : Fin j → Bool, μ (bitPrefix r j ⁻¹' {e}) = 2⁻¹ ^ j) :
    DyadicLevel μ (MeasurableSpace.comap (bitPrefix r j) inferInstance) := by
  classical
  refine DyadicLevel.of_fintype (ι := Fin j → Bool) (by simp)
    (D := fun e ↦ bitPrefix r j ⁻¹' {e})
    (fun e ↦ ⟨(comap_measurable _) (measurableSet_singleton e),
      hmass e⟩) ?_ ?_ ?_
  · intro e f hef
    exact Disjoint.preimage _ (disjoint_singleton.mpr hef)
  · ext ω
    simp
  · intro A hA
    obtain ⟨I, _, rfl⟩ := hA
    exact ⟨I, .of_forall fun ω ↦ by simp⟩

/-- Stopping a Paley–Walsh path at the last of finitely many independent fair bits gives
a martingale for the prefix filtration sampled at natural times. Later bits need only be
measurable. -/
theorem martingale_paleyWalshProcess_min {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [IsProbabilityMeasure μ]
    (hr : ∀ i, Measurable (r i)) {N : ℕ}
    (hind : iIndepFun (fun i : Fin N ↦ r i) μ)
    (hfair : ∀ i < N, ∀ b, μ (r i ⁻¹' {b}) = 2⁻¹)
    (x : E) (v : (k : ℕ) → (Fin k → Bool) → E) :
    Martingale (fun j : ℕ ↦ paleyWalshProcess r x v ((min j N : ℕ) : ℤ))
      ((binaryFiltration hr).comp (τ := fun j : ℕ ↦ (j : ℤ)) Nat.mono_cast) μ := by
  have hadp : StronglyAdapted
      ((binaryFiltration hr).comp (τ := fun j : ℕ ↦ (j : ℤ)) Nat.mono_cast)
      (fun j : ℕ ↦ paleyWalshProcess r x v ((min j N : ℕ) : ℤ)) := by
    intro j
    exact (stronglyAdapted_paleyWalshProcess hr x v ((min j N : ℕ) : ℤ)).mono
      (by
        rw [Filtration.comp_apply]
        exact (binaryFiltration hr).mono (Int.ofNat_le.mpr (min_le_left j N)))
  apply martingale_nat hadp (fun j ↦ integrable_paleyWalshProcess hr x v _)
  intro j
  by_cases hj : j < N
  · have hj' : j + 1 ≤ N := by omega
    have h := condExp_comap_bitPrefix_succ_ae_eq j
      (measurable_bitPrefix (fun i ↦ hr i)) (hr j)
      (indepFun_bitPrefix (fun i ↦ hr i) hind ⟨j, hj⟩) (hfair j hj)
      (paleyWalshCube x v (j + 1))
    have heq : paleyWalshCube x v (j + 1) ∘ bitPrefix r (j + 1) =
        paleyWalshProcess r x v (j + 1) := by
      simpa only [Int.toNat_natCast, Int.toNat_natCast_add_one] using
        (paleyWalshProcess_eq_comp_bitPrefix r x v (j + 1)).symm
    rw [heq] at h
    simp only [Nat.min_eq_left hj.le, Nat.min_eq_left hj', Filtration.comp_apply,
      binaryFiltration_apply, Int.toNat_natCast]
    refine (h.trans (.of_forall fun ω ↦ ?_)).symm
    simp only [paleyWalshCube_succ, Fin.init_snoc, Fin.snoc_last, Bool.false_eq_true, ↓reduceIte]
    rw [paleyWalshProcess_eq_comp_bitPrefix]
    simp only [Int.toNat_natCast, Function.comp_apply]
    module
  · have hNj : N ≤ j := by omega
    simp only [Nat.min_eq_right hNj, Nat.min_eq_right (hNj.trans (Nat.le_succ j))]
    have hadpj := hadp j
    simp only [Nat.min_eq_right hNj] at hadpj
    exact .of_forall fun ω ↦ (congrFun (condExp_of_stronglyMeasurable (μ := μ)
      (((binaryFiltration hr).comp Nat.mono_cast).le j) hadpj
      (integrable_paleyWalshProcess hr x v _)) ω).symm

/-- Paley–Walsh increments on the uniform finite Boolean cube form an Lᵖ difference
sequence for its binary filtration, at every extended exponent. -/
theorem lpDifferences_paleyWalshIncrement_finiteWordBits {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (n : ℕ)
    (v : (k : ℕ) → (Fin k → Bool) → E) (p : ℝ≥0∞) :
    LpDifferences (uniformOn Set.univ)
      ((binaryFiltration (fun _ ↦ Measurable.of_discrete :
        ∀ k, Measurable (finiteWordBits n k))).comp Nat.mono_cast)
      p (fun i : Fin n ↦ paleyWalshIncrement (finiteWordBits n) v i) := by
  let r := finiteWordBits n
  let hr : ∀ k, Measurable (r k) := fun _ ↦ .of_discrete
  let f (j : ℕ) := paleyWalshProcess r (0 : E) v ((min j n : ℕ) : ℤ)
  have hf := martingale_paleyWalshProcess_min hr (iIndepFun_finiteWordBits n)
    (fun _ hk ↦ uniformOn_finiteWordBits_preimage_singleton hk) (0 : E) v
  rw [lpDifferences_iff]
  intro i
  refine ⟨?_, .of_discrete, fun A hA _ ↦ ⟨IntegrableOn.of_finite A.toFinite, ?_⟩⟩
  · rw [Filtration.comp_apply, binaryFiltration_apply]
    exact (stronglyMeasurable_paleyWalshIncrement r v i).aestronglyMeasurable
  · have hinc : paleyWalshIncrement r v i = f (i + 1) - f i := by
      ext ω
      simp [f, paleyWalshProcess_natCast_add_one]
    rw [hinc]
    simp only [Pi.sub_apply]
    rw [integral_sub (hf.integrable (i + 1)).integrableOn (hf.integrable i).integrableOn,
      ← hf.setIntegral_eq (Nat.le_succ i) hA, sub_self]

omit [MeasurableSpace Ω] in
/-- A deterministic scalar transform of a stopped zero-start Paley–Walsh path at its
horizon multiplies each path coefficient by the corresponding scalar. -/
theorem scalarTransform_paleyWalshProcess_min {𝕜 E : Type*} [Semiring 𝕜]
    [AddCommGroup E] [Module 𝕜 E] (r : ℕ → Ω → Bool)
    (v : (k : ℕ) → (Fin k → Bool) → E) (c : ℕ → 𝕜) (n : ℕ) :
    scalarTransform (fun j _ ↦ c (j - 1))
      (fun j : ℕ ↦ paleyWalshProcess r (0 : E) v ((min j n : ℕ) : ℤ)) n =
      paleyWalshProcess r 0 (fun k e ↦ c k • v k e) n := by
  funext ω
  simp only [scalarTransform_apply, zero_min, Nat.cast_zero]
  rw [paleyWalshProcess_of_nonpos (r := r) (x := (0 : E))
    (v := v) (j := 0) le_rfl, smul_zero, zero_add]
  conv_rhs => rw [paleyWalshProcess_apply, Int.toNat_natCast, zero_add]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn := Finset.mem_range.mp hk
  rw [Nat.min_eq_left (by omega : k + 1 ≤ n), Nat.min_eq_left hkn.le,
    Nat.cast_add_one]
  simp [paleyWalshIncrement_apply, smul_ite]

end TauCeti
