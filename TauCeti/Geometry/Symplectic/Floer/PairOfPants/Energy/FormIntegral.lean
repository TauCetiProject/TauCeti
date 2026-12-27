/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Annulus
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Manifold
import TauCeti.Geometry.Symplectic.Floer.Compactness.FormIntegral
import TauCeti.Geometry.Symplectic.Floer.LowEnergyNeck.FormIntegral
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.OffFinset
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pullback

/-!
# Closed two-forms over Floer pairs of pants of bounded energy

Let `ω` be a nondegenerate two-form on a closed manifold `M`, and let `K` and `J` be Floer data on
the pair of pants `S = ℂ ∖ {0, 1}` which are cylindrical far out on the ends: on the end `q` the
perturbation `K` is `H_q(t) dt` and `J` is a time-dependent structure `J_q(t)`, for Hamiltonians
`H_q` of period one with isolated one-periodic orbits. This file shows that the energy of a solution
`u : S → M` of the Floer equation `(du - X_K)^{0,1} = 0` controls the integral of every closed
two-form `φ` along `u`: for every `E` there is a constant `C` with `‖∫_{S_R} u^* φ‖ ≤ C` for all
`C³` solutions of energy at most `E` and all truncations `S_R` of `S`
(`IsNondegenerate.exists_forall_norm_setIntegral_truncation_le_of_floer`, in the namespace
`TauCeti.SmoothTwoForm`).

The solutions are not assumed to converge along the ends, and the pullback `u^* φ` is not assumed
to be integrable over `S`. A fixed truncation is compact, and over a compact part of the domain the
integral is bounded in terms of the energy
(`IsNondegenerate.exists_forall_norm_setIntegral_le_of_floer_of_isCompact`). The annuli of the ends
beyond it are arbitrarily long; in the positive end charts they are Floer cylinders of the end data,
of energy at most `E`, over which the integral is bounded independently of the length
(`IsNondegenerate.exists_forall_norm_rectangleIntegral_le_of_floer`). The bound over the annuli only
uses the equation that the map solves on the end
(`IsNondegenerate.exists_forall_norm_setIntegral_annulus_le_of_floer`), so it also applies to maps
that solve the Floer equation of the end data on the ends and no such equation on the rest of `S`.

In the pair-of-pants product solutions are counted by the classes they span with caps of the
asymptotic orbits. Applied to the closed forms whose periods determine these classes, the bound
shows that solutions of bounded energy represent only finitely many of them.

## Main results

* `TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_setIntegral_truncation_le_of_floer`:
  the integral of a closed two-form over the truncations of a Floer pair of pants is bounded in
  terms of the energy.
* `TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_setIntegral_annulus_le_of_floer`: the
  same over the annuli of one end, for maps that are Floer cylinders of the end data there.
* `TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_setIntegral_annulus_le_of_floer_of_lt`:
  the same over the annuli between two heights of one end, for maps that are Floer cylinders of the
  end data between these heights only.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS, 2012,
  Sections 8.1 (the energy of solutions of the inhomogeneous equation) and 12.4 (the pair-of-pants
  product).
* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in The Floer Memorial Volume,
  Progr. Math. 133 (1995), 483–524.
-/

public section

open Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
open scoped ENNReal Manifold

namespace TauCeti.SmoothTwoForm

open Floer TauCeti.ThricePuncturedSphere.Puncture

variable {E HM M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [T2Space M]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {ω : SmoothTwoForm I M} {φ : RoughForm I M G 2}
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **The bound over the annuli of a part of an end.** Let `H_q` be a `C³` Hamiltonian of period one
with isolated one-periodic orbits, and `J_q(t)` a `C²` family of structures of period one tamed by
`ω`. Then the integrals of a closed two-form `φ` over the annuli between two heights `a ≥ 0` and
`a'` of the end `q` of `C³` maps `u` of the pair of pants whose reading in the positive end chart
solves the Floer equation of `H_q(t) dt` and `J_q(t)`, with energy at most `E₀`, between these
heights, are bounded independently of the length of the annuli. The constant depends only on `φ`,
`E₀` and the end data, and not on `a` and `a'` or on the equation that `u` solves elsewhere. -/
theorem IsNondegenerate.exists_forall_norm_setIntegral_annulus_le_of_floer_of_lt
    (hω : ω.IsNondegenerate) (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0) (q : Puncture)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry (H q)))
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jq z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hJp : Periodic Jq 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x))
    (hiso : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      ∀ᶠ p in 𝓝 (y 0), ∀ y' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
        y' 0 = p → y' = y) (E₀ : ℝ) :
    ∃ C, ∀ ⦃u : ℝ × ℝ → M⦄, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u thricePuncturedSphereReal →
      ∀ ⦃a a' : ℝ⦄, 0 ≤ a →
      (∀ z : ℝ × ℝ, a < z.1 → z.1 < a' → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jq z.2 ((u ∘ positiveEndChart q) z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          (u ∘ positiveEndChart q) z).toLinearMap) →
      ∫⁻ z in Ioo a a' ×ˢ Icc 0 1, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (u ∘ positiveEndChart q) z) ≤
          ENNReal.ofReal E₀ →
      ∀ ⦃b R : ℝ⦄, a < b → b ≤ R → R < a' →
        ‖∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R ∩
          {z | b < (positiveEndCoord q z).1},
        φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]‖ ≤ C := by
  have : IsManifold I 1 M := IsManifold.of_le (n := (⊤ : ℕ∞)) (by simp)
  obtain ⟨C, hC⟩ := hω.exists_forall_norm_rectangleIntegral_le_of_floer hφ hdφ
    (contMDiff_uncurry_positiveEndHamiltonian hHs) (periodic_positiveEndHamiltonian hH) hJ hJp hJt
    (fun x hx ↦ (forall_mem_periodicSolutions_positiveEndHamiltonian_eventually_eq (B := univ)
      (fun y hy _ ↦ (hiso y hy).mono fun _ h y' hy' _ ↦ h y' hy') x hx fun _ ↦ mem_univ _).mono
        fun _ h x' hx' ↦ h x' hx' fun _ ↦ mem_univ _) E₀
  refine ⟨C, fun u hu a a' ha hfl hE b R hab hbR hR ↦ ?_⟩
  rw [← rectangleIntegral_comp_positiveEndChart (hφ.of_le (by norm_num)) (hu.of_le (by norm_num)) q
    (ha.trans hab.le) hbR]
  -- The part of the end is a Floer cylinder of the end data on the band `(a, a') × ℝ`.
  exact hC (hu.comp (contDiff_positiveEndChart q _).contMDiff.contMDiffOn
      fun z hz ↦ positiveEndChart_mem_thricePuncturedSphereReal (ha.trans_lt hz.1.1))
    (fun s _ t ↦ by simp only [comp_apply, positiveEndChart_add_one])
    (fun z hz ↦ hfl z hz.1.1 hz.1.2) hE b ⟨hab, hbR.trans_lt hR⟩ R ⟨hab.trans_le hbR, hR⟩ hbR

/-- **The bound over the annuli of an end.** The bound of
`IsNondegenerate.exists_forall_norm_setIntegral_annulus_le_of_floer_of_lt` for maps `u` whose
reading in the positive end chart solves the Floer equation of `H_q(t) dt` and `J_q(t)` on the whole
end beyond a height `a ≥ 0`, with energy at most `E₀` there. -/
theorem IsNondegenerate.exists_forall_norm_setIntegral_annulus_le_of_floer
    (hω : ω.IsNondegenerate) (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0) (q : Puncture)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry (H q)))
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jq z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hJp : Periodic Jq 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x))
    (hiso : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      ∀ᶠ p in 𝓝 (y 0), ∀ y' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
        y' 0 = p → y' = y) (E₀ : ℝ) :
    ∃ C, ∀ ⦃u : ℝ × ℝ → M⦄, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u thricePuncturedSphereReal →
      ∀ ⦃a : ℝ⦄, 0 ≤ a →
      (∀ z : ℝ × ℝ, a < z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jq z.2 ((u ∘ positiveEndChart q) z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          (u ∘ positiveEndChart q) z).toLinearMap) →
      ∫⁻ z in Ioi a ×ˢ Icc 0 1, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (u ∘ positiveEndChart q) z) ≤
          ENNReal.ofReal E₀ →
      ∀ ⦃b R : ℝ⦄, a < b → b ≤ R → ‖∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R ∩
          {z | b < (positiveEndCoord q z).1},
        φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]‖ ≤ C :=
  (hω.exists_forall_norm_setIntegral_annulus_le_of_floer_of_lt hφ hdφ q hH hHs hJ hJp hJt hiso
    E₀).imp fun _ hC _ hu _ ha hfl hE _ R hab hbR ↦ hC hu ha (fun z hz _ ↦ hfl z hz)
      ((lintegral_mono_set (prod_mono Ioo_subset_Ioi_self subset_rfl)).trans hE) hab hbR
      (lt_add_one R)

/-- **Closed two-forms over Floer pairs of pants of bounded energy.** Let `ω` be a nondegenerate
two-form on a closed manifold `M`. Let `K` be a perturbation datum on the pair of pants `S` which is
`C¹` on `S × M`, and `J(z, x)` almost complex structures tamed by `ω`, `C²` in the charts of `M`
over `S`. Suppose that beyond the height `T₀` of every end `q` the perturbation is `H_q(t) dt` in
the end chart and the structure is `J_q(t)` in the positive end chart, for `C³` Hamiltonians `H_q`
of period one whose one-periodic orbits are isolated. Then for every closed `C¹` two-form `φ` on `M`
and every `E₀` there is a constant `C` such that `‖∫_{S_R} u^* φ‖ ≤ C` for every `C³` solution `u`
of the Floer equation `(du - X_K)^{0,1} = 0` on `S` of energy at most `E₀` and every truncation
`S_R`. -/
theorem IsNondegenerate.exists_forall_norm_setIntegral_truncation_le_of_floer
    (hω : ω.IsNondegenerate) (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0)
    (hK : ∀ (w : ThricePuncturedSphere) x, ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
      (fun p : ℂ × M ↦ K p.1 p.2) ((w : ℂ), x))
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry (H q)))
    (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)
    (hiso : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      ∀ᶠ p in 𝓝 (y 0), ∀ y' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
        y' 0 = p → y' = y) (E₀ : ℝ) :
    ∃ C, ∀ ⦃u : ℝ × ℝ → M⦄, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u thricePuncturedSphereReal →
      (∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
          (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap) →
      ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≤ ENNReal.ofReal E₀ →
      ∀ R, ‖∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R,
        φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]‖ ≤ C := by
  have : IsManifold I 1 M := IsManifold.of_le (n := (⊤ : ℕ∞)) (by simp)
  have hφ₀ : IsSmoothForm I 0 φ := hφ.of_le (by norm_num)
  have hHs₁ (q : Puncture) := (hHs q).of_le (show (1 : WithTop ℕ∞) ≤ 3 by norm_num)
  set a := max T₀ 2
  have ha : 0 ≤ a := le_max_of_le_right zero_le_two
  -- The truncation `S_{a + 1}` is compact, so the integrals over its parts are bounded.
  have hX (v : ℂ) (α : M) := continuousOn_hamiltonianVectorFieldInChartAt_uncurry_const (R := Unit)
    (T := (univ ×ˢ (Complex.equivRealProdCLM.symm ⁻¹' truncation (a + 1))) ×ˢ
      (extChartAt I α).target)
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 0) (U := thricePuncturedSphereReal)
      (fun z hz x ↦ ((contMDiffOn_thricePuncturedSphereReal_prod_univ_of_forall_contMDiffAt hK
        v).contMDiffAt ((isOpen_thricePuncturedSphereReal.prod isOpen_univ).mem_nhds
          (mk_mem_prod hz (mem_univ x)))).of_le (by norm_num)) α).continuousOn
    fun p hp ↦ ⟨preimage_truncation_subset_thricePuncturedSphereReal _ hp.1.2, hp.2⟩
  obtain ⟨C, hC⟩ := hω.exists_forall_norm_setIntegral_le_of_floer_of_isCompact hφ₀
    (isCompact_univ.prod (isCompact_preimage_truncation (a + 1))) (hX 1) (hX Complex.I)
    (J := fun (_ : Unit) ↦ J) (fun α ↦ continuousOn_almostComplexInChartAt_uncurry_const
      (hJ α).continuousOn fun p hp ↦
        ⟨preimage_truncation_subset_thricePuncturedSphereReal _ hp.1.2, hp.2⟩)
    (fun p hp ↦ hJt _ (preimage_truncation_subset_thricePuncturedSphereReal _ hp.2)) E₀
  -- The end structures are those of `J` along the circles at the height `a`.
  have hmem (q : Puncture) (t : ℝ) : positiveEndChart q (a, t) ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal (lt_max_of_lt_right two_pos)
  have hJa (q : Puncture) (t : ℝ) (x : M) : J (positiveEndChart q (a, t)) x = Jq q t x :=
    hJe q a t x (le_max_left _ _)
  choose C' hC' using fun q ↦ hω.exists_forall_norm_setIntegral_annulus_le_of_floer hφ hdφ q (hH q)
    (hHs q) (contDiffOn_almostComplexInChartAt_of_contDiff_comp hJ
      ((contDiff_positiveEndChart q 2).comp (contDiff_const.prodMk contDiff_id)) (hmem q) (hJa q))
    (fun t ↦ funext fun x ↦ by rw [← hJa, ← hJa, positiveEndChart_add_one])
    (fun t x ↦ hJa q t x ▸ hJt _ (hmem q t) x) (hiso q) E₀
  refine ⟨max C (C + ∑ q, C' q), fun u hu hfl hE ↦ ?_⟩
  have hu₁ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal := hu.of_le (by norm_num)
  have hud := hu₁.mdifferentiableOn one_ne_zero
  refine norm_setIntegral_preimage_truncation_le (T := a + 1) (by linarith)
    (integrableOn_preimage_truncation_apply_mfderiv hφ₀ hu₁) (fun R hR ↦ ?_)
    fun q R hR ↦ hC' q hu ha
      (fun z hz ↦ isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_of_max_le (hKH q) (hH q)
        (hHs₁ q) (hJe q) hu₁ hfl z hz.le)
      ((setLIntegral_floerEnergyDensity_comp_positiveEndChart_le q (hKH q) (hH q)
        (fun t ↦ ((hHs₁ q).comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable one_ne_zero)
        hud ha (le_max_left _ _)).trans hE) (lt_add_one a) hR
  have hRS := preimage_truncation_subset_thricePuncturedSphereReal R
  exact hC (p := ()) (isCompact_preimage_truncation R).measurableSet
    (fun z hz ↦ ⟨mem_univ _, truncation_mono hR hz⟩)
    (fun z hz ↦ hud.mdifferentiableAt (isOpen_thricePuncturedSphereReal.mem_nhds (hRS hz)))
    (fun z hz ↦ hfl z (hRS hz)) ((lintegral_mono_set hRS).trans hE)

end TauCeti.SmoothTwoForm
