/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.FloerOperator
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.Compactness.UniformLimit

/-!
# Locally uniform limits of translated ends of Floer pairs of pants are limits in `C¹`

Let `w_k` be Floer pairs of pants on `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, for data
that far out on the end `q` are those of a cylinder, and let `σ_k → ∞`. Read in the positive end
chart `φ'_q` and translated by `σ_k`, the map `w_k` is a solution of the Floer equation of the end
on larger and larger parts of the cylinder. This file shows that if the translates
`ζ ↦ w_k(φ'_q(ζ + (σ_k, 0)))` converge locally uniformly on the cylinder, then the limit is `C¹` and
their derivatives converge as well. As in
`TauCeti.Geometry.Symplectic.Floer.Compactness.UniformLimit`, no bound on the energies is needed.

## Main results

* `TauCeti.SymplecticForm.tendstoLocallyUniformly_fderiv_comp_positiveEndChart_add`.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the convergence of pairs of pants along the ends.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Section 4.2 and Appendix B.4.
-/

public section

open Filter Function Metric Set Topology TauCeti.ThricePuncturedSphere

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {q : Puncture} {H : Puncture → ℝ → V → ℝ} {J : ℝ × ℝ → V → AlmostComplexStructure V}
  {Je : ℝ → V → AlmostComplexStructure V} {R₁ : ℝ} {Ks Kt : ℝ × ℝ → V → ℝ}

/-- **Locally uniform limits of translated ends are limits in `C¹`.** Let the data `J` and
`K = Ks ds + Kt dt` on `S` agree beyond the height `R₁` of the end `q` with the data `Je`,
`positiveEndHamiltonian H q` of the end, of class `C¹` and `C²`. Let `w_k` be maps which for large
`k` are smooth solutions of the Floer equation on `S`, and let `σ_k → ∞`. If the translates
`ζ ↦ w_k(φ'_q(ζ + (σ_k, 0)))` converge to `v`, locally uniformly on the cylinder, then `v` is `C¹`
and their derivatives converge to that of `v`, locally uniformly. -/
theorem tendstoLocallyUniformly_fderiv_comp_positiveEndChart_add (ω : SymplecticForm V)
    (hH : Periodic (H q) 1) (hHs : ContDiff ℝ 2 (uncurry (H q)))
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2)
    (hK : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {w : ℕ → ℝ × ℝ → V} {σ : ℕ → ℝ} {v : ℝ × ℝ → V} (hσ : Tendsto σ atTop atTop)
    (hw : ∀ᶠ k in atTop, ContDiffOn ℝ (⊤ : ℕ∞) (w k) thricePuncturedSphereReal)
    (hwF : ∀ᶠ k in atTop, ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (w k) z = 0)
    (hlim : TendstoLocallyUniformly
      (fun k ζ ↦ (w k ∘ positiveEndChart q) (ζ + (σ k, 0))) v atTop) :
    ContDiff ℝ 1 v ∧ TendstoLocallyUniformly
      (fun k ζ ↦ fderiv ℝ (w k ∘ positiveEndChart q) (ζ + (σ k, 0))) (fderiv ℝ v) atTop := by
  -- On a ball the translates are eventually solutions of the Floer equation of the end.
  have hball (m : ℕ) : ContDiffOn ℝ 1 v (ball 0 m) ∧ TendstoLocallyUniformlyOn
      (fun k ζ ↦ fderiv ℝ (w k ∘ positiveEndChart q) (ζ + (σ k, 0))) (fderiv ℝ v) atTop
        (ball 0 m) := by
    have hfar : ∀ᶠ k in atTop, ∀ ζ ∈ ball (0 : ℝ × ℝ) m, max R₁ 2 ≤ (ζ + (σ k, 0)).1 := by
      filter_upwards [hσ.eventually_ge_atTop (max R₁ 2 + m)] with k hk ζ hζ
      have h : |ζ.1| < m := (norm_fst_le ζ).trans_lt (mem_ball_zero_iff.1 hζ)
      simp only [Prod.fst_add]
      linarith [(abs_lt.1 h).1]
    have hsm : ∀ᶠ k in atTop, ContDiffOn ℝ (⊤ : ℕ∞)
        (fun ζ ↦ (w k ∘ positiveEndChart q) (ζ + (σ k, 0))) (ball 0 m) := by
      filter_upwards [hw, hfar] with k hk hζ
      exact (hk.comp_positiveEndChart q).comp (contDiff_id.add contDiff_const).contDiffOn
        fun ζ h ↦ ⟨two_pos.trans_le ((le_max_right R₁ 2).trans (hζ ζ h)), mem_univ _⟩
    have hfl : ∀ᶠ k in atTop, ∀ ζ ∈ ball (0 : ℝ × ℝ) m,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          (Je ζ.2 ((w k ∘ positiveEndChart q) (ζ + (σ k, 0))))
          (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun ζ ↦ positiveEndHamiltonian H q ζ.2)
            (fun ζ ↦ (w k ∘ positiveEndChart q) (ζ + (σ k, 0))) ζ : ℝ × ℝ →ₗ[ℝ] V) := by
      filter_upwards [hw, hwF, hfar] with k hk hkF hζ ζ h
      exact isComplexLinearMap_perturbedFDeriv_comp_add_right (σ k) ζ
        ((ω.floerOperator_eq_zero_iff (fun p y ↦ Je p.2 y) _ _ _ _).1
          (floerOperator_comp_positiveEndChart_eq_zero_of_le ω hH hHs hJeq hK
            (hk.of_le (by simp)) hkF (hζ ζ h)))
    obtain ⟨h₁, h₂, -⟩ := ω.tendstoLocallyUniformlyOn_fderiv_of_tendstoLocallyUniformlyOn
      isOpen_ball contDiffOn_const
      (contDiff_uncurry_cylindrical (contDiff_uncurry_positiveEndHamiltonian hHs)).contDiffOn
      (ContDiff.uncurry_comp_snd
        (f := fun t x ↦ (Je t x).toLinearMap.toContinuousLinearMap) hJe).contDiffOn hsm hfl
      hlim.tendstoLocallyUniformlyOn
    exact ⟨h₁, h₂.congr fun k ζ _ ↦ fderiv_comp_add_right _⟩
  refine ⟨contDiff_iff_contDiffAt.2 fun ζ ↦ ?_, ?_⟩
  · obtain ⟨m, hm⟩ := exists_nat_gt ‖ζ‖
    exact (hball m).1.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hm))
  · rw [← tendstoLocallyUniformlyOn_univ, ← iUnion_ball_nat (0 : ℝ × ℝ)]
    exact tendstoLocallyUniformlyOn_iUnion (fun m ↦ isOpen_ball) fun m ↦ (hball m).2

end TauCeti.SymplecticForm
