/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Connecting
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Concatenation.Basic
public import TauCeti.Geometry.Symplectic.Floer.Cylinder.Neck.Basic
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Chain
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Ends
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Family
import TauCeti.Geometry.Symplectic.Floer.Continuation.Homotopy
import TauCeti.Geometry.Symplectic.Floer.Cylinder.Chain
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Compactness of continuation cylinders for long concatenations

Let `(V, ω)` be a finite-dimensional symplectic vector space and `B` a compact subset. Let
`(J₁, H₁)` be a homotopy of Floer data from `(J₋, H₋)` to `(J, H)` and `(J₂, H₂)` one from `(J, H)`
to `(J₊, H₊)`, smooth, of period one in `t`, tamed by `ω` on `B` and constant in `s` for `|s| ≥ S`.
This file describes the limits, as `R → ∞`, of continuation cylinders in `B` for the concatenated
data `(H₁ #_R H₂, J₁ #_R J₂)` (`TauCeti.Floer.concatHomotopy`), which on the neck `|s| ≤ R - S` are
those of `(J, H)`.

* **Energy.** The cylinders from an orbit `x` of `H₋` to an orbit `z` of `H₊` have energy at most a
  constant that does not depend on `R`
  (`TauCeti.SymplecticForm.`
  `exists_forall_connectingCylinderSet_concatHomotopy_subset_floerCylinderSet`): the energy is the
  difference of the actions of `z` and `x` minus the integral of `∂_s (H₁ #_R H₂)`, which vanishes
  outside translates of two fixed compact sets.
* **Limits.** Floer cylinders for data that become equal to fixed data on every compact set
  subconverge to a Floer cylinder for these (`TauCeti.SymplecticForm.`
  `exists_subseq_tendstoLocallyUniformly_of_eventually_eq_of_mem_floerCylinderSet`).
  So the translates by `R` and by `-R` of the cylinders subconverge to a continuation cylinder `u`
  of `(J₁, H₁)` and a continuation cylinder `v` of `(J₂, H₂)`.
* **Breaking.** On the neck the cylinders are Floer necks of `(J, H)`
  (`TauCeti.SymplecticForm.isFloerNeck_of_mem_floerCylinderSet_concatHomotopy`). When the orbits of
  the three Hamiltonians in `B` are nondegenerate, the positive end of `u` is joined to the negative
  end of `v` by a finite chain of connecting trajectories of `(J, H)`
  (`TauCeti.SymplecticForm.IsFloerNeck.reflTransGen_isActionIncreasingConnection_of_tendsto`). In
  the same way `x` is joined to the negative end of `u`, and the positive end of `v` to `z`, by the
  breaking of translates of continuation cylinders at the ends
  (`TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Chain`)
  (`TauCeti.SymplecticForm.`
  `exists_subseq_tendstoLocallyUniformly_of_mem_connectingCylinderSet_concatHomotopy`).

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), 143–229, Section 3.4, on the composition of continuation maps.
* M. Audin, M. Damian, *Morse theory and Floer homology*, Universitext, Springer (2014), Chapter 11,
  on the composition of continuation maps.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {B : Set V}

/-- Let the data `(J₁, K_{s,1}, K_{t,1})` and `(J₂, K_{s,2}, K_{t,2})` be cylindrical near the ends,
the first with the positive end data `(J, H)` and the second with the negative end data `(J, H)`. A
Floer cylinder for the data concatenated with the parameter `R`, with values in `B` and energy at
most `E`, is a Floer neck over `(S - R, R - S)` for `(J, H)`. -/
theorem isFloerNeck_of_mem_floerCylinderSet_concatHomotopy
    {J₁ J₂ : ℝ × ℝ → V → AlmostComplexStructure V} {Ks₁ Ks₂ Kt₁ Kt₂ : ℝ × ℝ → V → ℝ}
    {Jm J Jp : ℝ → V → AlmostComplexStructure V} {Hm H Hp : ℝ → V → ℝ} {S : ℝ} {w₁ w₂ : ℝ × ℝ → V}
    (hcyl₁ : IsCylindricalNearEnds J₁ Ks₁ Kt₁ Jm J Hm H S w₁)
    (hcyl₂ : IsCylindricalNearEnds J₂ Ks₂ Kt₂ J Jp H Hp S w₂) {R E : ℝ} {w : ℝ × ℝ → V}
    (hw : w ∈ ω.floerCylinderSet (concatHomotopy J₁ J₂ R) (concatHomotopy Ks₁ Ks₂ R)
      (concatHomotopy Kt₁ Kt₂ R) B E) :
    ω.IsFloerNeck H J B E (Ioo (S - R) (R - S)) w := by
  have hdata (ζ : ℝ × ℝ) (hζ : ζ.1 ∈ Ioo (S - R) (R - S)) :
      concatHomotopy J₁ J₂ R ζ = J ζ.2 ∧ concatHomotopy Ks₁ Ks₂ R ζ = 0 ∧
        concatHomotopy Kt₁ Kt₂ R ζ = H ζ.2 := by
    have h : S ≤ (ζ + (R, 0)).1 := by simp only [Prod.fst_add]; linarith [hζ.1]
    -- The `ds` parts vanish beyond the radius `S`.
    have hKs₁ (z : ℝ × ℝ) (hz : S ≤ z.1) : Ks₁ z = 0 :=
      hcyl₁.hamiltonianS_eq_zero z fun h ↦ hz.not_gt h.2
    have hKs₂ (z : ℝ × ℝ) (hz : z.1 ≤ -S) : Ks₂ z = 0 :=
      hcyl₂.hamiltonianS_eq_zero z fun h ↦ hz.not_gt h.1
    rw [concatHomotopy_of_le_sub hcyl₁.almostComplex_eq_of_le hcyl₂.almostComplex_eq_of_le_neg
      hζ.2.le, concatHomotopy_of_le_sub (D := fun _ ↦ 0) hKs₁ hKs₂ hζ.2.le,
      concatHomotopy_of_le_sub hcyl₁.hamiltonianT_eq_of_le hcyl₂.hamiltonianT_eq_of_le_neg hζ.2.le,
      hcyl₁.almostComplex_eq_of_le _ h, hKs₁ _ h, hcyl₁.hamiltonianT_eq_of_le _ h]
    simp
  refine ⟨(contDiff_of_mem_floerCylinderSet hw).contDiffOn,
    fun s _ ↦ periodic_of_mem_floerCylinderSet hw s, fun s _ t ↦ mem_of_mem_floerCylinderSet hw _,
    fun ζ hζ ↦ ?_, ?_⟩
  · rw [← (hdata ζ hζ.1).1, ← ω.perturbedFDeriv_congr w (hdata ζ hζ.1).2.1 (hdata ζ hζ.1).2.2]
    exact isComplexLinearMap_of_mem_floerCylinderSet hw ζ
  · rw [setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Icc) fun ζ hζ ↦ by
      rw [← ω.floerEnergyDensity_congr_perturbation w (hdata ζ hζ.1).2.1 (hdata ζ hζ.1).2.2]]
    exact (lintegral_mono_set (prod_mono (subset_univ _) le_rfl)).trans
      (setLIntegral_floerEnergyDensity_le_of_mem_floerCylinderSet hw)

section Concat

variable {J₁ J₂ : ℝ × ℝ → V → AlmostComplexStructure V} {H₁ H₂ : ℝ × ℝ → V → ℝ}
  {Jm J Jp : ℝ → V → AlmostComplexStructure V} {Hm H Hp : ℝ → V → ℝ} {S : ℝ} {w₁ w₂ : ℝ × ℝ → V}

variable (hcyl₁ : IsCylindricalNearEnds J₁ (fun _ _ ↦ 0) H₁ Jm J Hm H S w₁)
  (hcyl₂ : IsCylindricalNearEnds J₂ (fun _ _ ↦ 0) H₂ J Jp H Hp S w₂)
  (hH₁ : ContDiff ℝ (⊤ : ℕ∞) (uncurry H₁)) (hH₂ : ContDiff ℝ (⊤ : ℕ∞) (uncurry H₂))
  (hJ₁ : ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × V ↦ (J₁ p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hJ₂ : ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × V ↦ (J₂ p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hH₁per : ∀ s t, H₁ (s, t + 1) = H₁ (s, t)) (hH₂per : ∀ s t, H₂ (s, t + 1) = H₂ (s, t))
  (hB : IsCompact B) (hJ₁t : ∀ z, ∀ y ∈ B, ω.Tames (J₁ z y)) (hJ₂t : ∀ z, ∀ y ∈ B, ω.Tames (J₂ z y))

include hcyl₁ hcyl₂ hH₁ hH₂ hJ₁ hJ₂ hH₁per hH₂per hB hJ₁t hJ₂t

/-- **The energy of the continuation cylinders of a concatenation is bounded uniformly in `R`.** Let
`(J₁, H₁)` and `(J₂, H₂)` be homotopies of Floer data from `(J₋, H₋)` to `(J, H)` and from `(J, H)`
to `(J₊, H₊)`, smooth, tamed by `ω` on the compact set `B`, with Hamiltonians of period one in `t`,
and constant in `s` for `|s| ≥ S`. For solutions `x` and `z` of the Hamiltonian equations of `H₋`
and `H₊` there is a number `E` such that, for all `R > |S|`, the continuation cylinders in `B` from
`x` to `z` for the data `(H₁ #_R H₂, J₁ #_R J₂)` have energy at most `E`. -/
theorem exists_forall_connectingCylinderSet_concatHomotopy_subset_floerCylinderSet {x z : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hm t) (x t)) t)
    (hz : ∀ t, HasDerivAt z (ω.hamiltonianVectorField (Hp t) (z t)) t) :
    ∃ E, ∀ R, |S| < R → ω.connectingCylinderSet (concatHomotopy J₁ J₂ R) (fun _ _ ↦ 0)
        (concatHomotopy H₁ H₂ R) B x z ⊆
      ω.floerCylinderSet (concatHomotopy J₁ J₂ R) (fun _ _ ↦ 0) (concatHomotopy H₁ H₂ R) B E := by
  obtain ⟨b₁, hb₁, hb₁0, hHb₁⟩ := exists_integrable_neg_fderiv_le (hH₁.of_le (by simp))
    hcyl₁.hamiltonianT_eq_of_le_neg hcyl₁.hamiltonianT_eq_of_le hB
  obtain ⟨b₂, hb₂, hb₂0, hHb₂⟩ := exists_integrable_neg_fderiv_le (hH₂.of_le (by simp))
    hcyl₂.hamiltonianT_eq_of_le_neg hcyl₂.hamiltonianT_eq_of_le hB
  refine ⟨ω.hamiltonianAction Hp z - ω.hamiltonianAction Hm x + ((∫ ζ, b₁ ζ) + ∫ ζ, b₂ ζ),
    fun R hR ↦ ?_⟩
  have hSR := (abs_lt.1 hR).2
  have hcyl := hcyl₁.concat hcyl₂ (hJ₁.of_le (by simp)) contDiff_const (hH₁.of_le (by simp))
    (hJ₂.of_le (by simp)) contDiff_const (hH₂.of_le (by simp)) hR w₁
  rw [concatHomotopy_const] at hcyl
  have : (volume : Measure (ℝ × ℝ)).IsAddRightInvariant :=
    inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddRightInvariant
  have hb₁' : Integrable fun ζ ↦ b₁ (ζ + (R, 0)) := hb₁.comp_add_right _
  have hb₂' : Integrable fun ζ ↦ b₂ (ζ - (R, 0)) := hb₂.comp_sub_right _
  refine (connectingCylinderSet_subset_floerCylinderSet hcyl
    (hcyl₁.contDiff_concatHomotopy_hamiltonianT hcyl₂ hH₁ hH₂ hSR)
    (hcyl₁.contDiff_concatHomotopy_almostComplex hcyl₂ hJ₁ hJ₂ hSR)
    (concatHomotopy_add_one hH₁per hH₂per) hB
    (concatHomotopy_induction (P := fun j : V → AlmostComplexStructure V ↦ ∀ y ∈ B, ω.Tames (j y))
      hJ₁t hJ₂t R) hx hz (b := fun ζ ↦ b₁ (ζ + (R, 0)) + b₂ (ζ - (R, 0)))
    (hb₁'.add hb₂').integrableOn fun ζ hζ y hy ↦ ?_).trans
    (floerCylinderSet_mono subset_rfl ?_)
  · -- Near `ζ` the concatenation is a translate of one of the two homotopies.
    rcases lt_or_ge ζ.1 (R - S) with h | h
    · have hev : (fun w ↦ concatHomotopy H₁ H₂ R w y) =ᶠ[𝓝 ζ] fun w ↦ H₁ (w + (R, 0)) y :=
        ((continuous_fst.tendsto ζ).eventually_lt_const h).mono fun w hw ↦ congrFun
          (concatHomotopy_of_le_sub hcyl₁.hamiltonianT_eq_of_le hcyl₂.hamiltonianT_eq_of_le_neg
            hw.le) y
      rw [hev.fderiv_eq, fderiv_comp_add_right (f := fun w ↦ H₁ w y)]
      linarith [hHb₁ (ζ + (R, 0)) (by simpa using hζ.2) y hy, hb₂0 (ζ - (R, 0))]
    · have h' : -(R - S) < ζ.1 := by linarith
      have hev : (fun w ↦ concatHomotopy H₁ H₂ R w y) =ᶠ[𝓝 ζ] fun w ↦ H₂ (w - (R, 0)) y :=
        ((continuous_fst.tendsto ζ).eventually_const_lt h').mono fun w hw ↦ congrFun
          (concatHomotopy_of_neg_sub_le hcyl₁.hamiltonianT_eq_of_le hcyl₂.hamiltonianT_eq_of_le_neg
            hw.le) y
      rw [hev.fderiv_eq, fderiv_comp_sub (f := fun w ↦ H₂ w y)]
      linarith [hHb₂ (ζ - (R, 0)) (by simpa using hζ.2) y hy, hb₁0 (ζ + (R, 0))]
  · gcongr
    refine (setIntegral_le_integral (hb₁'.add hb₂')
      (.of_forall fun ζ ↦ add_nonneg (hb₁0 _) (hb₂0 _))).trans_eq ?_
    rw [integral_add' hb₁' hb₂', integral_add_right_eq_self b₁, integral_sub_right_eq_self b₂]

/-- Cylinders of bounded energy for longer and longer concatenations converge, near the two
homotopies and along a subsequence, to a cylinder for each. -/
private theorem exists_subseq_tendstoLocallyUniformly_of_mem_floerCylinderSet_concatHomotopy
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {w : ℕ → ℝ × ℝ → V} {E : ℝ}
    (hw : ∀ n, w n ∈ ω.floerCylinderSet (concatHomotopy J₁ J₂ (R n)) (fun _ _ ↦ 0)
      (concatHomotopy H₁ H₂ (R n)) B E) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u ∈ ω.floerCylinderSet J₁ (fun _ _ ↦ 0) H₁ B E,
      ∃ v ∈ ω.floerCylinderSet J₂ (fun _ _ ↦ 0) H₂ B E,
        TendstoLocallyUniformly (fun n z ↦ w (φ n) (z - (R (φ n), 0))) u atTop ∧
        TendstoLocallyUniformly (fun n z ↦ fderiv ℝ (w (φ n)) (z - (R (φ n), 0))) (fderiv ℝ u)
          atTop ∧
        TendstoLocallyUniformly (fun n z ↦ w (φ n) (z + (R (φ n), 0))) v atTop ∧
        TendstoLocallyUniformly (fun n z ↦ fderiv ℝ (w (φ n)) (z + (R (φ n), 0))) (fderiv ℝ v)
          atTop := by
  have hneg (a : ℝ) (z : ℝ × ℝ) : z + (-a, 0) = z - (a, 0) := by ext <;> simp [sub_eq_add_neg]
  have hper (r a : ℝ) (s t : ℝ) : concatHomotopy H₁ H₂ r ((s, t + 1) + (a, 0)) =
      concatHomotopy H₁ H₂ r ((s, t) + (a, 0)) := by
    simpa using concatHomotopy_add_one hH₁per hH₂per (R := r) (s + a) t
  obtain ⟨φ, hφ, u, hu, hwu, hdwu⟩ :=
    exists_subseq_tendstoLocallyUniformly_of_eventually_eq_of_mem_floerCylinderSet
      (Ks := fun _ _ ↦ 0) contDiff_const hH₁ hJ₁ hB hJ₁t (fun _ _ _ ↦ rfl)
      (fun n ↦ hper (R n) (-R n)) (fun r ↦
        (hR.eventually_ge_atTop (r + |S|)).mono fun n hn z hz ↦ by
        have h : (z + (-R n, 0)).1 ≤ R n - S := by
          simp only [Prod.fst_add]
          linarith [(abs_lt.1 hz).2, le_abs_self S, (abs_nonneg _).trans_lt hz, abs_nonneg S]
        rw [concatHomotopy_of_le_sub hcyl₁.almostComplex_eq_of_le hcyl₂.almostComplex_eq_of_le_neg
          h, concatHomotopy_of_le_sub hcyl₁.hamiltonianT_eq_of_le hcyl₂.hamiltonianT_eq_of_le_neg h,
          hneg, sub_add_cancel]
        exact ⟨rfl, rfl, rfl⟩) fun n ↦ comp_add_right_mem_floerCylinderSet (hw n) (-R n)
  obtain ⟨ψ, hψ, v, hv, hwv, hdwv⟩ :=
    exists_subseq_tendstoLocallyUniformly_of_eventually_eq_of_mem_floerCylinderSet
      (Ks := fun _ _ ↦ 0) contDiff_const hH₂ hJ₂ hB hJ₂t (fun _ _ _ ↦ rfl)
      (fun n ↦ hper (R (φ n)) (R (φ n))) (fun r ↦
        ((hR.comp hφ.tendsto_atTop).eventually_ge_atTop (r + |S|)).mono fun n hn z hz ↦ by
        have h : -(R (φ n) - S) ≤ (z + (R (φ n), 0)).1 := by
          simp only [Prod.fst_add]
          linarith [(abs_lt.1 hz).1, le_abs_self S, (abs_nonneg _).trans_lt hz, abs_nonneg S,
            show r + |S| ≤ R (φ n) from hn]
        rw [concatHomotopy_of_neg_sub_le hcyl₁.almostComplex_eq_of_le
          hcyl₂.almostComplex_eq_of_le_neg h, concatHomotopy_of_neg_sub_le
          hcyl₁.hamiltonianT_eq_of_le hcyl₂.hamiltonianT_eq_of_le_neg h]
        simp) fun n ↦ comp_add_right_mem_floerCylinderSet (hw (φ n)) (R (φ n))
  simp only [hneg] at hwu hdwu
  replace hdwu := hdwu.congr fun n z ↦ fderiv_comp_sub (f := w (φ n)) (x := z) (R (φ n), 0)
  exact ⟨φ ∘ ψ, hφ.comp hψ, u, hu, v, hv, hwu.comp_tendsto hψ.tendsto_atTop,
    hdwu.comp_tendsto hψ.tendsto_atTop, hwv, hdwv.congr fun n z ↦ fderiv_comp_add_right _⟩

variable (hJ₁per : ∀ s t, J₁ (s, t + 1) = J₁ (s, t)) (hJ₂per : ∀ s t, J₂ (s, t + 1) = J₂ (s, t))
  {Lm L Lp : ℝ≥0} (hLm : LipschitzWith Lm (ω.timeDependentHamiltonianSuspension Hm))
  (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
  (hLp : LipschitzWith Lp (ω.timeDependentHamiltonianSuspension Hp))
  (hndm : ∀ y : ℝ → V, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (y 0))
  (hnd : ∀ y : ℝ → V, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
  (hndp : ∀ y : ℝ → V, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (y 0))
include hJ₁per hJ₂per hndm hnd hndp

/-- The chains of trajectories that break off cylinders of bounded energy for longer and longer
concatenations. -/
private theorem reflTransGen_of_mem_floerCylinderSet_concatHomotopy
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) (hRS : ∀ n, |S| < R n) {w : ℕ → ℝ × ℝ → V} {E : ℝ}
    {x x' : ω.periodicOrbitsIn Hm B} {y y' : ω.periodicOrbitsIn H B}
    {z z' : ω.periodicOrbitsIn Hp B}
    (hw : ∀ n, w n ∈ ω.floerCylinderSet (concatHomotopy J₁ J₂ (R n)) (fun _ _ ↦ 0)
      (concatHomotopy H₁ H₂ (R n)) B E)
    (hwx : ∀ n, TendstoUniformly (fun s t ↦ w n (s, t)) x atBot)
    (hwz : ∀ n, TendstoUniformly (fun s t ↦ w n (s, t)) z atTop)
    {u v : ℝ × ℝ → V} (hu : u ∈ ω.floerCylinderSet J₁ (fun _ _ ↦ 0) H₁ B E)
    (hux' : TendstoUniformly (fun s t ↦ u (s, t)) x' atBot)
    (huy : TendstoUniformly (fun s t ↦ u (s, t)) y atTop)
    (hv : v ∈ ω.floerCylinderSet J₂ (fun _ _ ↦ 0) H₂ B E)
    (hvy' : TendstoUniformly (fun s t ↦ v (s, t)) y' atBot)
    (hvz' : TendstoUniformly (fun s t ↦ v (s, t)) z' atTop)
    (hwu : TendstoLocallyUniformly (fun n z ↦ w n (z - (R n, 0))) u atTop)
    (hdwu : TendstoLocallyUniformly (fun n z ↦ fderiv ℝ (w n) (z - (R n, 0))) (fderiv ℝ u) atTop)
    (hwv : TendstoLocallyUniformly (fun n z ↦ w n (z + (R n, 0))) v atTop)
    (hdwv : TendstoLocallyUniformly (fun n z ↦ fderiv ℝ (w n) (z + (R n, 0))) (fderiv ℝ v)
      atTop) :
    Relation.ReflTransGen (ω.IsActionIncreasingConnection Hm Jm B) x.val x'.val ∧
      Relation.ReflTransGen (ω.IsActionIncreasingConnection H J B) y.val y'.val ∧
      Relation.ReflTransGen (ω.IsActionIncreasingConnection Hp Jp B) z'.val z.val := by
  have hcyl (n : ℕ) := hcyl₁.concat hcyl₂ (hJ₁.of_le (by simp)) contDiff_const
    (hH₁.of_le (by simp)) (hJ₂.of_le (by simp)) contDiff_const (hH₂.of_le (by simp)) (hRS n) w₁
  simp only [concatHomotopy_const] at hcyl
  obtain ⟨hJm, hHm⟩ := hcyl₁.contDiff_endData_neg hJ₁ hH₁
  obtain ⟨hJ, hH⟩ := hcyl₁.contDiff_endData_pos hJ₁ hH₁
  obtain ⟨hJp, hHp⟩ := hcyl₂.contDiff_endData_pos hJ₂ hH₂
  refine ⟨?_, ?_, ?_⟩
  · exact reflTransGen_isActionIncreasingConnection_of_tendstoLocallyUniformly_comp_sub_atBot hHm
      (hcyl₁.periodic_hamiltonian_neg hH₁per) hJm (hcyl₁.periodic_almostComplex_neg hJ₁per) hB
      (hcyl₁.tames_almostComplex_neg hJ₁t) hLm hndm hcyl₁ (fun _ _ ↦ rfl) hH₁per hcyl
      (fun _ _ _ ↦ rfl) (fun _ ↦ concatHomotopy_add_one hH₁per hH₂per) hw hwx hu hux' hwu hdwu
  · have hw1 (n : ℕ) : ContDiff ℝ 1 (w n) := contDiff_of_mem_floerCylinderSet (hw n)
    have hu1 : ContDiff ℝ 1 u := contDiff_of_mem_floerCylinderSet hu
    have hv1 : ContDiff ℝ 1 v := contDiff_of_mem_floerCylinderSet hv
    simp only [sub_eq_add_neg, Prod.neg_mk, neg_zero] at hwu hdwu
    refine IsFloerNeck.reflTransGen_isActionIncreasingConnection_of_tendsto hH
      (hcyl₁.periodic_hamiltonian_pos hH₁per) hJ (hcyl₁.periodic_almostComplex_pos hJ₁per) hB
      (hcyl₁.tames_almostComplex_pos hJ₁t) hL hnd
      (fun n ↦ isFloerNeck_of_mem_floerCylinderSet_concatHomotopy hcyl₁ hcyl₂
        (by simpa only [concatHomotopy_const] using hw n)) hR y y'
      (u := u) (v := v) (fun s _ ↦ by simpa [sub_eq_add_neg] using hwu.tendsto_at (s, 0))
      (fun s _ ↦ ω.tendsto_hamiltonianAction_comp_add hH.continuous (c := fun n ↦ -R n)
        (.of_forall fun n ↦ (hw1 n).contDiffOn) hu1 hwu hdwu)
      (fun s _ ↦ by simpa using hwv.tendsto_at (s, 0))
      (fun s _ ↦ ω.tendsto_hamiltonianAction_comp_add hH.continuous
        (.of_forall fun n ↦ (hw1 n).contDiffOn) hv1 hwv hdwv)
      (huy.tendsto_at 0) ?_ (hvy'.tendsto_at 0) ?_
    · exact tendsto_hamiltonianAction_of_mem_floerCylinderSet hcyl₁ contDiff_const hH₁ hJ₁
        (fun _ _ ↦ rfl) hH₁per hB hJ₁t hH hu (periodicOrbitsIn.hasDerivAt y) huy
    · exact tendsto_hamiltonianAction_of_mem_floerCylinderSet hcyl₂ contDiff_const hH₂ hJ₂
        (fun _ _ ↦ rfl) hH₂per hB hJ₂t hH hv (periodicOrbitsIn.hasDerivAt y') hvy'
  · exact reflTransGen_isActionIncreasingConnection_of_tendstoLocallyUniformly_comp_add_atTop hHp
      (hcyl₂.periodic_hamiltonian_pos hH₂per) hJp (hcyl₂.periodic_almostComplex_pos hJ₂per) hB
      (hcyl₂.tames_almostComplex_pos hJ₂t) hLp hndp hcyl₂ hcyl hw hwz hv hvz' hwv hdwv

/-- **Breaking of continuation cylinders for long concatenations.** Let `(J₁, H₁)` and `(J₂, H₂)` be
homotopies of Floer data from `(J₋, H₋)` to `(J, H)` and from `(J, H)` to `(J₊, H₊)`, smooth, of
period one in `t`, tamed by `ω` on the compact set `B`, and constant in `s` for `|s| ≥ S`. Let the
suspended vector fields of `H₋`, `H` and `H₊` be globally Lipschitz, and let their one-periodic
orbits in `B` be nondegenerate. Let `w_n` be continuation cylinders in `B` from `x` to `z` for the
concatenated data `(H₁ #_{R_n} H₂, J₁ #_{R_n} J₂)`, with `R_n → ∞`.

Then there are a subsequence, a continuation cylinder `u` of `(J₁, H₁)` from `x'` to `y` and a
continuation cylinder `v` of `(J₂, H₂)` from `y'` to `z'`, with values in `B`, such that along the
subsequence `w_n(s - R_n, t)` converges to `u` and `w_n(s + R_n, t)` to `v`, in `C¹` and locally
uniformly. Moreover `x` and `x'`, `y` and `y'`, and `z'` and `z` are joined by finite chains of
connecting trajectories in `B` for `(J₋, H₋)`, `(J, H)` and `(J₊, H₊)`, along each of which the
action increases strictly. -/
theorem exists_subseq_tendstoLocallyUniformly_of_mem_connectingCylinderSet_concatHomotopy
    {x : ω.periodicOrbitsIn Hm B} {z : ω.periodicOrbitsIn Hp B} {R : ℕ → ℝ}
    (hR : Tendsto R atTop atTop) {w : ℕ → ℝ × ℝ → V}
    (hw : ∀ n, w n ∈ ω.connectingCylinderSet (concatHomotopy J₁ J₂ (R n)) (fun _ _ ↦ 0)
      (concatHomotopy H₁ H₂ (R n)) B x z) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (x' : ω.periodicOrbitsIn Hm B) (y y' : ω.periodicOrbitsIn H B)
      (z' : ω.periodicOrbitsIn Hp B),
      ∃ u ∈ ω.connectingCylinderSet J₁ (fun _ _ ↦ 0) H₁ B x' y,
      ∃ v ∈ ω.connectingCylinderSet J₂ (fun _ _ ↦ 0) H₂ B y' z',
        (TendstoLocallyUniformly (fun n ζ ↦ w (φ n) (ζ - (R (φ n), 0))) u atTop ∧
          TendstoLocallyUniformly (fun n ζ ↦ fderiv ℝ (w (φ n)) (ζ - (R (φ n), 0))) (fderiv ℝ u)
            atTop ∧
          TendstoLocallyUniformly (fun n ζ ↦ w (φ n) (ζ + (R (φ n), 0))) v atTop ∧
          TendstoLocallyUniformly (fun n ζ ↦ fderiv ℝ (w (φ n)) (ζ + (R (φ n), 0))) (fderiv ℝ v)
            atTop) ∧
        Relation.ReflTransGen (ω.IsActionIncreasingConnection Hm Jm B) x.val x'.val ∧
        Relation.ReflTransGen (ω.IsActionIncreasingConnection H J B) y.val y'.val ∧
        Relation.ReflTransGen (ω.IsActionIncreasingConnection Hp Jp B) z'.val z.val := by
  obtain ⟨E, hE⟩ := exists_forall_connectingCylinderSet_concatHomotopy_subset_floerCylinderSet hcyl₁
    hcyl₂ hH₁ hH₂ hJ₁ hJ₂ hH₁per hH₂per hB hJ₁t hJ₂t (periodicOrbitsIn.hasDerivAt x)
    (periodicOrbitsIn.hasDerivAt z)
  -- Only the cylinders with `|S| < R_n` matter.
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hR.eventually_gt_atTop |S|)
  have hRN (n : ℕ) : |S| < R (n + N) := hN _ (Nat.le_add_left N n)
  have hR' : Tendsto (fun n ↦ R (n + N)) atTop atTop := hR.comp (tendsto_add_atTop_nat N)
  obtain ⟨φ, hφ, u, hu, v, hv, hwu, hdwu, hwv, hdwv⟩ :=
    exists_subseq_tendstoLocallyUniformly_of_mem_floerCylinderSet_concatHomotopy hcyl₁ hcyl₂ hH₁ hH₂
      hJ₁ hJ₂ hH₁per hH₂per hB hJ₁t hJ₂t hR' fun n ↦ hE _ (hRN n) (hw (n + N))
  obtain ⟨x', hx'p, hx', hx'B, hux'⟩ :=
    exists_periodic_tendstoUniformly_atBot_of_mem_floerCylinderSet
      hcyl₁ contDiff_const hH₁ hJ₁ (fun _ _ ↦ rfl) hH₁per hJ₁per hB hJ₁t hLm hndm hu
  obtain ⟨y, hyp, hy, hyB, huy⟩ := exists_periodic_tendstoUniformly_atTop_of_mem_floerCylinderSet
    hcyl₁ contDiff_const hH₁ hJ₁ (fun _ _ ↦ rfl) hH₁per hJ₁per hB hJ₁t hL hnd hu
  obtain ⟨y', hy'p, hy', hy'B, hvy'⟩ :=
    exists_periodic_tendstoUniformly_atBot_of_mem_floerCylinderSet
      hcyl₂ contDiff_const hH₂ hJ₂ (fun _ _ ↦ rfl) hH₂per hJ₂per hB hJ₂t hL hnd hv
  obtain ⟨z', hz'p, hz', hz'B, hvz'⟩ :=
    exists_periodic_tendstoUniformly_atTop_of_mem_floerCylinderSet
      hcyl₂ contDiff_const hH₂ hJ₂ (fun _ _ ↦ rfl) hH₂per hJ₂per hB hJ₂t hLp hndp hv
  exact ⟨fun n ↦ φ n + N, fun _ _ h ↦ Nat.add_lt_add_right (hφ h) N,
    ⟨x', mem_periodicOrbitsIn.2 ⟨hx'p, hx', hx'B⟩⟩, ⟨y, mem_periodicOrbitsIn.2 ⟨hyp, hy, hyB⟩⟩,
    ⟨y', mem_periodicOrbitsIn.2 ⟨hy'p, hy', hy'B⟩⟩, ⟨z', mem_periodicOrbitsIn.2 ⟨hz'p, hz', hz'B⟩⟩,
    u, mem_connectingCylinderSet.2 ⟨⟨E, hu⟩, hux', huy⟩,
    v, mem_connectingCylinderSet.2 ⟨⟨E, hv⟩, hvy', hvz'⟩, ⟨hwu, hdwu, hwv, hdwv⟩,
    reflTransGen_of_mem_floerCylinderSet_concatHomotopy hcyl₁ hcyl₂ hH₁ hH₂ hJ₁ hJ₂ hH₁per hH₂per hB
      hJ₁t hJ₂t hJ₁per hJ₂per hLm hL hLp hndm hnd hndp (hR'.comp hφ.tendsto_atTop) (fun n ↦ hRN _)
      (fun n ↦ hE _ (hRN _) (hw _)) (fun n ↦ (mem_connectingCylinderSet.1 (hw _)).2.1)
      (fun n ↦ (mem_connectingCylinderSet.1 (hw _)).2.2) hu hux' huy hv hvy'
      hvz' hwu hdwu hwv hdwv⟩

end Concat

end TauCeti.SymplecticForm
