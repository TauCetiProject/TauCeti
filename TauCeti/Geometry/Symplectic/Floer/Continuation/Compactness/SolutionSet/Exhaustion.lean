/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet
import TauCeti.Geometry.Symplectic.Floer.Compactness.NoBubbling.Exhaustion
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Floer cylinders as limits of solutions over longer and longer windows

Let `(J, K_s, K_t)` be smooth Floer data on the cylinder, with `K_s` and `K_t` of period one in `t`,
and let `J` be tamed by `ω` on a compact set `B`. Let `w_n` be maps which, for every `j`, are for
large `n` solutions of the Floer equation of these data over the window `(-j, j) × ℝ`, of period
one in `t` there, with values in `B` and with energy at most `E` over `(-j, j) × [0, 1]`. The period
turns the energy bound into a bound on every square `(-j, j) × (-j, j)`, so the compactness theorem
for local solutions applies on the exhaustion of the plane by these squares: a subsequence of the
`w_n` converges in `C¹`, locally uniformly, to a Floer cylinder in `B` of energy at most `E`.

This covers Floer cylinders for data which become equal to fixed data on every compact set,
translates of Floer necks, and long cylinders inside other Floer solutions.

## Main results

* `TauCeti.SymplecticForm.exists_subseq_tendstoLocallyUniformly_mem_floerCylinderSet`: solutions
  over longer and longer windows subconverge to a Floer cylinder. The energy over the squares is
  bounded by `TauCeti.SymplecticForm.setLIntegral_floerEnergyDensity_le_natCast_mul_of_periodicOn`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness of the moduli spaces of Floer cylinders.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Theorem 4.1.1 and Appendix B.4.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology ENNReal

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
  {B : Set V} {E : ℝ}

/-- **Floer cylinders as limits of solutions over longer and longer windows.** Let the data
`(J, K_s, K_t)` be smooth, with `K_s` and `K_t` of period one in `t`, and let `J` be tamed by `ω`
on the compact set `B`. Let `w_n` be maps such that, for every `j`, for large `n` the map `w_n` is
`C¹` on `(-j, j) × ℝ`, of period one in `t` there, with values in `B` there, solves the Floer
equation of `(J, K_s, K_t)` there, and has energy at most `E` over `(-j, j) × [0, 1]`. Then a
subsequence of the `w_n` converges in `C¹`, locally uniformly, to a Floer cylinder in `B` of energy
at most `E` for `(J, K_s, K_t)`. -/
theorem exists_subseq_tendstoLocallyUniformly_mem_floerCylinderSet
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry Ks)) (hKt : ContDiff ℝ (⊤ : ℕ∞) (uncurry Kt))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hB : IsCompact B) (hJt : ∀ z, ∀ y ∈ B, ω.Tames (J z y))
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    {w : ℕ → ℝ × ℝ → V}
    (hw : ∀ j : ℕ, ∀ᶠ n in atTop, ContDiffOn ℝ 1 (w n) (Ioo (-(j : ℝ)) j ×ˢ univ) ∧
      (∀ s ∈ Ioo (-(j : ℝ)) j, ∀ t, w n (s, t + 1) = w n (s, t)) ∧
      MapsTo (w n) (Ioo (-(j : ℝ)) j ×ˢ univ) B ∧
      (∀ z ∈ Ioo (-(j : ℝ)) j ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z (w n z)) (ω.perturbedFDeriv Ks Kt (w n) z : ℝ × ℝ →ₗ[ℝ] V)) ∧
      ∫⁻ z in Ioo (-(j : ℝ)) j ×ˢ Icc 0 1, ENNReal.ofReal (ω.floerEnergyDensity Ks Kt (w n) z) ≤
        ENNReal.ofReal E) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v ∈ ω.floerCylinderSet J Ks Kt B E,
      TendstoLocallyUniformly (fun n ↦ w (φ n)) v atTop ∧
      TendstoLocallyUniformly (fun n ↦ fderiv ℝ (w (φ n))) (fderiv ℝ v) atTop := by
  set U : ℕ → Set (ℝ × ℝ) := fun j ↦ Ioo (-(j : ℝ)) j ×ˢ Ioo (-(j : ℝ)) j
  have hU : ⋃ j, U j = univ := iUnion_eq_univ_iff.2 fun z ↦ by
    obtain ⟨j, hj⟩ := exists_nat_gt ‖z‖
    exact ⟨j, abs_lt.1 ((norm_fst_le z).trans_lt hj), abs_lt.1 ((norm_snd_le z).trans_lt hj)⟩
  have hmono : Monotone U := fun i j hij ↦ by
    have h : (i : ℝ) ≤ j := mod_cast hij
    exact prod_mono (Ioo_subset_Ioo (by linarith) h) (Ioo_subset_Ioo (by linarith) h)
  have hUw (j : ℕ) : U j ⊆ Ioo (-(j : ℝ)) j ×ˢ univ := prod_mono subset_rfl (subset_univ _)
  -- The period turns the energy bound over one period into one over the square `U j`.
  obtain ⟨φ, v, hφ, hv, hvB, hvF, hvE, hconv, hdconv⟩ :=
    ω.exists_subseq_tendstoLocallyUniformlyOn_fderiv_iUnion (U := U) (Ks := Ks) (Kt := Kt) (J := J)
      (fun j ↦ isOpen_Ioo.prod isOpen_Ioo) hmono hB hKs.contDiffOn hKt.contDiffOn
      hJ.contDiffOn (fun z _ ↦ hJt z) (u := w)
      (fun j ↦ (hw j).mono fun n h ↦ h.1.mono (hUw j))
      (fun j ↦ (hw j).mono fun n h ↦ h.2.2.1.mono_left (hUw j))
      (fun j ↦ (hw j).mono fun n h z hz ↦ h.2.2.2.1 z (hUw j hz))
      (E := fun j ↦ (2 * j : ℕ) * E) fun j ↦ (hw j).mono fun n h ↦
        setLIntegral_floerEnergyDensity_le_natCast_mul_of_periodicOn hKsper hKtper isOpen_Ioo
          h.2.1 h.2.2.2.2 (n := -j) fun t ht ↦
            ⟨by simpa using ht.1.le, by push_cast; linarith [ht.2]⟩
  rw [hU] at hv hvB hvF hvE hconv hdconv
  rw [tendstoLocallyUniformlyOn_univ] at hconv hdconv
  refine ⟨φ, hφ, v, mem_floerCylinderSet.2 ⟨contDiffOn_univ.1 hv, fun s t ↦ ?_,
    fun z ↦ hvB (mem_univ z), fun z ↦ hvF z (mem_univ z), ?_⟩, hconv, hdconv⟩
  · obtain ⟨j, hj⟩ := exists_nat_gt |s|
    refine tendsto_nhds_unique (hconv.tendsto_at (s, t + 1))
      ((hconv.tendsto_at (s, t)).congr' ((hφ.tendsto_atTop.eventually (hw j)).mono fun n hn ↦ ?_))
    exact (hn.2.1 s (abs_lt.1 hj) t).symm
  · refine hvE _ (subset_univ _) (MeasurableSet.univ.prod measurableSet_Icc) _ fun j ↦
      (hw j).mono fun n h ↦ (lintegral_mono_set ?_).trans h.2.2.2.2
    exact fun z hz ↦ ⟨hz.2.1, hz.1.2⟩

end TauCeti.SymplecticForm
