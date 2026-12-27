/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.AlmostComplex.Manifold.Continuation
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Continuation
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Manifold
import TauCeti.Geometry.Manifold.ContMDiff.HalfCylinder
import TauCeti.Geometry.Symplectic.Floer.Compactness.FormIntegral
import TauCeti.Geometry.Symplectic.Floer.Continuation.FormIntegral
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.LongNeck.Neck
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Annulus

/-!
# Closed two-forms over the pair-of-pants continuation family at bounded energy

Continuation maps intertwine the pair-of-pants products of two choices of end Hamiltonians. The
homotopy that proves it counts the solutions of the Floer equations on the pair of pants
`S = ℂ ∖ {0, 1}` of the perturbations
`K_L = TauCeti.Floer.pairOfPantsContinuationPerturbation G H L` and the structures
`J_L = TauCeti.SmoothTwoForm.Compatible.pairOfPantsContinuationAlmostComplex h₀ J₁ J₂ hJ₁ hJ₂ L`,
with continuation necks at the positions `L_q` on the ends. This file shows that the energy of such
a solution `u` controls the integral of every closed two-form `φ` along `u`, uniformly in the neck
positions: for every `E₀` there is a constant `C` with `‖∫_{S_R} u^* φ‖ ≤ C` for all neck positions
`L ∈ ℝ³`, all solutions `u` of energy at most `E₀` and all truncations `S_R` of `S`.

The neck positions are not confined to a compact set, and the data of the family have no common
cylindrical ends: the necks may lie at arbitrary heights. A truncation is cut at the height `3`.

* On `S_3` the data only depend on the neck positions clamped to `[0, 3]`
  (`TauCeti.Floer.pairOfPantsContinuationPerturbation_max_min_of_forall_le`), so the solutions
  solve there the Floer equations of a compact family of data, and the integral is bounded in terms
  of the energy
  (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_setIntegral_le_of_floer_of_isCompact`).
* Beyond the height `2` of an end `q`, the solution read in the positive end chart at the neck
  position, `z ↦ u(φ'_q(z + (L_q, 0)))`, is a continuation cylinder of data which do not depend on
  `L`. The integrals over continuation cylinders are bounded in terms of the energy, whatever the
  band on which they are defined (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
  `exists_forall_norm_rectangleIntegral_le_of_floer_of_ends`).

## Main results

* `exists_forall_norm_setIntegral_truncation_le_of_floer_pantsContinuation`, in the namespace
  `TauCeti.SmoothTwoForm.Compatible`: the integral of a closed two-form over the truncations of a
  member of the continuation family is bounded in terms of its energy, uniformly in the neck
  positions.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compatibility of the pair-of-pants product with continuation maps.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS, 2012,
  Sections 8.1 (the energy of solutions of the inhomogeneous equation) and 12.4 (the pair-of-pants
  product).
-/

public section

open Bundle Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
open scoped ENNReal Manifold

namespace TauCeti.SmoothTwoForm.Compatible

open Floer TauCeti.ThricePuncturedSphere.Puncture

variable {E HM M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {σ : SmoothTwoForm I M} {φ : RoughForm I M F 2}
  {J₀ : SmoothAlmostComplexStructure I M} {G H : Puncture → ℝ → M → ℝ}
  {J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M}
  {hJ₁ : ∀ q t, σ.Tames (J₁ q t)} {hJ₂ : ∀ q t, σ.Tames (J₂ q t)}

omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The structures `J_L(z)` of the continuation family, extended off `S`, are tame over `S` and read
`C²` in the charts of `M`, jointly in the neck positions `L` and the point `z` of `S`. -/
private theorem exists_forall_eq_pairOfPantsContinuationAlmostComplex (h₀ : σ.Compatible J₀)
    (hJ₁p : ∀ q, Periodic (J₁ q) 1) (hJ₂p : ∀ q, Periodic (J₂ q) 1)
    (hJ₁s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₁ q p.1).toEndomorphism p.2)))
    (hJ₂s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₂ q p.1).toEndomorphism p.2))) :
    ∃ Jf : (Puncture → ℝ) × (ℝ × ℝ) → SmoothAlmostComplexStructure I M,
      (∀ p (hz : p.2 ∈ thricePuncturedSphereReal), Jf p =
        h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ p.1 ⟨equivRealProdCLM.symm p.2, hz⟩) ∧
      (∀ p, p.2 ∈ thricePuncturedSphereReal → σ.Tames (Jf p)) ∧
      ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun p ↦ (Jf p).almostComplexStructureAt)
        ((univ ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target) := by
  classical
  let Jf : (Puncture → ℝ) × (ℝ × ℝ) → SmoothAlmostComplexStructure I M := fun p ↦
    if hz : p.2 ∈ thricePuncturedSphereReal then
      h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ p.1 ⟨equivRealProdCLM.symm p.2, hz⟩
    else J₀
  have hJf (p : (Puncture → ℝ) × (ℝ × ℝ)) (hz : p.2 ∈ thricePuncturedSphereReal) :
      Jf p = h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ p.1
        ⟨equivRealProdCLM.symm p.2, hz⟩ := dite_eq_left hz
  exact ⟨Jf, hJf, fun p hz ↦ hJf p hz ▸ h₀.tames_pairOfPantsContinuationAlmostComplex _ _ _ _ _ _,
    contDiffOn_almostComplexInChartAt_almostComplexStructureAt fun p hp x ↦
      h₀.contMDiffAt_of_eq_pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ hJ₁p hJ₂p hJ₁s hJ₂s
        (L := id) contDiff_id hJf hp.2 x⟩

/-- **The bound over a fixed truncation, uniformly in the neck positions.** The integrals of a
continuous two-form over the truncations `S_R`, `R ≤ T`, of the solutions of the Floer equations of
the continuation family of energy at most `E₀` are bounded: on `S_T` the data only depend on the
neck positions clamped to the compact interval `[0, T]`. -/
private theorem exists_forall_norm_setIntegral_truncation_le_pantsContinuation_of_le
    (h₀ : σ.Compatible J₀) (hφ : IsSmoothForm I 0 φ)
    (hJ₁p : ∀ q, Periodic (J₁ q) 1) (hJ₂p : ∀ q, Periodic (J₂ q) 1)
    (hJ₁s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₁ q p.1).toEndomorphism p.2)))
    (hJ₂s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₂ q p.1).toEndomorphism p.2)))
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry (H q))) {T : ℝ} (hT : 0 ≤ T) (E₀ : ℝ) :
    ∃ C, ∀ ⦃L : Puncture → ℝ⦄ ⦃u : ℝ × ℝ → M⦄,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal →
      (∀ z (hz : z ∈ thricePuncturedSphereReal),
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ L
            ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u z))
          (σ.perturbedMFDeriv
            (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x
              Complex.I) u z).toLinearMap) →
      ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x Complex.I)
        u z) ≤ ENNReal.ofReal E₀ →
      ∀ R ≤ T, ‖∫ z in equivRealProdCLM.symm ⁻¹' truncation R,
        φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]‖ ≤ C := by
  have hω := h₀.isNondegenerate
  obtain ⟨Jf, hJf, hJft, hJfs⟩ := h₀.exists_forall_eq_pairOfPantsContinuationAlmostComplex
    (hJ₁ := hJ₁) (hJ₂ := hJ₂) hJ₁p hJ₂p hJ₁s hJ₂s
  set D : Set ((Puncture → ℝ) × (ℝ × ℝ)) :=
    univ.pi (fun _ ↦ Icc 0 T) ×ˢ (equivRealProdCLM.symm ⁻¹' truncation T)
  have hD : IsCompact D :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_preimage_truncation T)
  have hDS : D ⊆ univ ×ˢ thricePuncturedSphereReal :=
    prod_mono (subset_univ _) (preimage_truncation_subset_thricePuncturedSphereReal T)
  have hX (v : ℂ) (α : M) := (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pantsContinuation
    (n := 0) hG hH (by simpa using hGs) (by simpa using hHs) (L := id) contDiff_id v
      α).continuousOn.mono (prod_mono hDS subset_rfl)
  obtain ⟨C, hC⟩ := hω.exists_forall_norm_setIntegral_le_of_floer_of_isCompact hφ hD (hX 1)
    (hX Complex.I) (J := fun p z ↦ (Jf (p, z)).almostComplexStructureAt)
    (fun α ↦ (hJfs α).continuousOn.mono (prod_mono hDS subset_rfl))
    (fun p hp ↦ hω.tames_iff.1 (hJft p (hDS hp).2)) E₀
  refine ⟨C, fun L u hu hfl hE R hR ↦ ?_⟩
  have hRS := preimage_truncation_subset_thricePuncturedSphereReal R
  -- Over `S_T` the data are those of the clamped neck positions.
  set L' : Puncture → ℝ := fun q ↦ max 0 (min (L q) T)
  have hle (z : ℝ × ℝ) (hz : z ∈ equivRealProdCLM.symm ⁻¹' truncation R) :=
    (mem_truncation.1 (truncation_mono hR hz)).2.2
  have hK (z : ℝ × ℝ) (hz : z ∈ equivRealProdCLM.symm ⁻¹' truncation R) (v : ℂ) :
      (fun x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x v) =
        fun x ↦ pairOfPantsContinuationPerturbation G H L' (equivRealProdCLM.symm z) x v :=
    funext fun x ↦ by
      rw [← pairOfPantsContinuationPerturbation_max_min_of_forall_le (hle z hz)]
  refine hC (p := L') (isCompact_preimage_truncation R).measurableSet
    (fun z hz ↦ ⟨fun q _ ↦ ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩,
      truncation_mono hR hz⟩)
    (fun z hz ↦ (hu.contMDiffAt
      (isOpen_thricePuncturedSphereReal.mem_nhds (hRS hz))).mdifferentiableAt one_ne_zero)
    (fun z hz ↦ ?_) (le_of_eq_of_le ?_ ((lintegral_mono_set hRS).trans hE))
  · have h := hfl z (hRS hz)
    rwa [← h₀.pairOfPantsContinuationAlmostComplex_max_min_of_forall_le J₁ J₂ hJ₁ hJ₂ (T := T)
        (w := ⟨equivRealProdCLM.symm z, hRS hz⟩) (hle z hz) L, ← hJf (L', z) (hRS hz),
      σ.perturbedMFDeriv_congr_perturbation u
        (Ks' := fun z x ↦ pairOfPantsContinuationPerturbation G H L' (equivRealProdCLM.symm z) x 1)
        (Kt' := fun z x ↦ pairOfPantsContinuationPerturbation G H L' (equivRealProdCLM.symm z) x
          Complex.I) (hK z hz 1) (hK z hz Complex.I)] at h
  · exact setLIntegral_congr_fun (isCompact_preimage_truncation R).measurableSet fun z hz ↦
      congrArg ENNReal.ofReal
        (σ.floerEnergyDensity_congr_perturbation u (hK z hz 1) (hK z hz Complex.I)).symm

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [T2Space M] in
/-- **Reading an end at a translated height.** The integral of a two-form over the part
`[a, b] × [0, 1]`, `0 < a`, of the positive end chart of `q` is the integral over the part
`[a - ρ, b - ρ] × [0, 1]` of the reading `z ↦ u(φ'_q(z + (ρ, 0)))`. -/
private theorem rectangleIntegral_comp_positiveEndChart_eq_add {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) (φ : RoughForm I M F 2)
    (q : Puncture) (ρ : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    rectangleIntegral φ (u ∘ positiveEndChart q) (a, 0) (b, 1) =
      rectangleIntegral φ (fun z ↦ u (positiveEndChart q (z + (ρ, 0)))) (a - ρ, 0) (b - ρ, 1) := by
  -- Near the part, `u ∘ φ'_q` agrees with a `C¹` map `v` on the whole cylinder.
  obtain ⟨m, hm, hma⟩ := exists_between ha
  obtain ⟨v, hv, -, hvu⟩ := exists_contMDiff_periodic_eq_of_contMDiffOn_Ioi_prod (n := 1)
    (u := u ∘ positiveEndChart q) hm (hu.comp
      (contDiff_positiveEndChart q _).contMDiff.contMDiffOn fun z hz ↦
        positiveEndChart_mem_thricePuncturedSphereReal hz.1)
    fun s t ↦ by simp only [comp_apply, positiveEndChart_add_one]
  have h := rectangleIntegral_comp_add_right φ (hv.mdifferentiable one_ne_zero) (ρ, 0)
    (a - ρ, 0) (b - ρ, 1)
  simp only [Prod.mk_add_mk, sub_add_cancel, add_zero] at h
  rw [rectangleIntegral_congr (v := v) fun z hz ↦ (hvu z ?_).symm, ← h]
  · refine rectangleIntegral_congr fun z hz ↦ hvu _ ?_
    rw [uIcc_of_le (by simpa using hab)] at hz
    rw [Prod.fst_add]
    linarith [hz.1.1]
  · rw [uIcc_of_le (by simpa using hab)] at hz
    exact hma.trans_le hz.1.1

/-- **The bound over continuation cylinders of the data of an end.** The integrals of a closed
two-form over the solutions, on bands and of energy at most `E₀`, of the continuation equation of
the end `q`, for the continuation homotopies from `G'_q` to `H'_q` and from `J₁ q (±t)` to
`J₂ q (±t)`, are bounded. -/
private theorem exists_forall_norm_rectangleIntegral_le_neck_pantsContinuation
    (h₀ : σ.Compatible J₀) (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0) (q : Puncture)
    (hJ₁p : Periodic (J₁ q) 1) (hJ₂p : Periodic (J₂ q) 1)
    (hJ₁s : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₁ q p.1).toEndomorphism p.2)))
    (hJ₂s : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₂ q p.1).toEndomorphism p.2)))
    (hG : Periodic (G q) 1) (hH : Periodic (H q) 1)
    (hGs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry (G q)))
    (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry (H q)))
    (hisoG : ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (G q t)) 1,
      ∀ᶠ p in 𝓝 (y 0), ∀ y' ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (G q t)) 1,
        y' 0 = p → y' = y)
    (hisoH : ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
      ∀ᶠ p in 𝓝 (y 0), ∀ y' ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
        y' 0 = p → y' = y) (E₀ : ℝ) :
    ∃ C, ∀ ⦃w : ℝ × ℝ → M⦄ ⦃a b : ℝ⦄,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 w (Ioo a b ×ˢ univ) →
      (∀ s ∈ Ioo a b, Periodic (fun t ↦ w (s, t)) 1) →
      (∀ z ∈ Ioo a b ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.continuationAlmostComplex (J₁ q) (J₂ q) (hJ₁ q) (hJ₂ q)
          (z.1, q.endSign * z.2)).almostComplexStructureAt (w z))
        (σ.perturbedMFDeriv (fun _ _ ↦ 0) (continuationHomotopy (positiveEndHamiltonian G q)
          (positiveEndHamiltonian H q)) w z).toLinearMap) →
      ∫⁻ z in Ioo a b ×ˢ Icc 0 1, ENNReal.ofReal (σ.floerEnergyDensity (fun _ _ ↦ 0)
        (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) w z) ≤
          ENNReal.ofReal E₀ →
      ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, x ≤ y → ‖rectangleIntegral φ w (x, 0) (y, 1)‖ ≤ C := by
  have hω := h₀.isNondegenerate
  have hiso {K : Puncture → ℝ → M → ℝ}
      (h : ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (K q t)) 1,
        ∀ᶠ p in 𝓝 (y 0), ∀ y' ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (K q t)) 1,
          y' 0 = p → y' = y) (x : ℝ → M)
      (hx : x ∈ periodicSolutions
        (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian K q t)) 1) :=
    (forall_mem_periodicSolutions_positiveEndHamiltonian_eventually_eq (B := univ)
      (fun y hy _ ↦ (h y hy).mono fun _ h y' hy' _ ↦ h y' hy') x hx fun _ ↦ mem_univ _).mono
        fun _ h x' hx' ↦ h x' hx' fun _ ↦ mem_univ _
  have hG₀ (t : ℝ) : continuationHomotopy (positiveEndHamiltonian G q)
      (positiveEndHamiltonian H q) (0, t) = positiveEndHamiltonian G q t :=
    congrFun (continuationHomotopy_eq_left_of_nonpos le_rfl) t
  have hH₁ (t : ℝ) : continuationHomotopy (positiveEndHamiltonian G q)
      (positiveEndHamiltonian H q) (1, t) = positiveEndHamiltonian H q t :=
    congrFun (continuationHomotopy_eq_right_of_one_le le_rfl) t
  exact hω.exists_forall_norm_rectangleIntegral_le_of_floer_of_ends hφ hdφ
    (H := continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q))
    (J := fun z ↦ (h₀.continuationAlmostComplex (J₁ q) (J₂ q) (hJ₁ q) (hJ₂ q)
      (z.1, q.endSign * z.2)).almostComplexStructureAt)
    (contMDiff_uncurry_continuationHomotopy (n := 3)
      (contMDiff_uncurry_positiveEndHamiltonian hGs)
      (contMDiff_uncurry_positiveEndHamiltonian hHs))
    (continuationHomotopy_add_one (periodic_positiveEndHamiltonian hG)
      (periodic_positiveEndHamiltonian hH))
    (h₀.contDiffOn_almostComplexInChartAt_continuationAlmostComplex_endSign_mul (n := 2) (J₁ q)
      (J₂ q) (hJ₁ q) (hJ₂ q) q hJ₁s hJ₂s)
    (fun s t ↦ congrArg SmoothAlmostComplexStructure.almostComplexStructureAt
      (periodic_comp_endSign_mul (q := q)
        (h₀.periodic_continuationAlmostComplex (J₁ q) (J₂ q) (hJ₁ q) (hJ₂ q) hJ₁p hJ₂p s) t))
    (fun z y ↦ hω.tames_iff.1 (h₀.tames_continuationAlmostComplex _ _ _ _ _) y) zero_le_one
    (fun s t hs ↦ continuationHomotopy_eq_of_nonpos hs t)
    (fun s t hs ↦ by
      rw [h₀.continuationAlmostComplex_of_nonpos _ _ _ _ (z := (s, q.endSign * t)) hs,
        h₀.continuationAlmostComplex_of_nonpos _ _ _ _ (z := (0, q.endSign * t)) le_rfl])
    (fun s t hs ↦ continuationHomotopy_eq_of_one_le hs t)
    (fun s t hs ↦ by
      rw [h₀.continuationAlmostComplex_of_one_le _ _ _ _ (z := (s, q.endSign * t)) hs,
        h₀.continuationAlmostComplex_of_one_le _ _ _ _ (z := (1, q.endSign * t)) le_rfl])
    (by simpa only [hG₀] using hiso hisoG) (by simpa only [hH₁] using hiso hisoH) E₀

/-- **The bound over the annuli of an end, uniformly in the neck positions.** The integrals of a
closed two-form over the annuli `3 < ±s ≤ R` of the end `q` of the solutions of the Floer equations
of the continuation family of energy at most `E₀` are bounded, whatever the neck positions and the
length of the annuli: the annuli are parts of continuation cylinders. -/
private theorem exists_forall_norm_setIntegral_annulus_le_pantsContinuation
    (h₀ : σ.Compatible J₀) (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0) (q : Puncture)
    (hJ₁p : Periodic (J₁ q) 1) (hJ₂p : Periodic (J₂ q) 1)
    (hJ₁s : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₁ q p.1).toEndomorphism p.2)))
    (hJ₂s : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₂ q p.1).toEndomorphism p.2)))
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry (H q)))
    (hisoG : ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (G q t)) 1,
      ∀ᶠ p in 𝓝 (y 0), ∀ y' ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (G q t)) 1,
        y' 0 = p → y' = y)
    (hisoH : ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
      ∀ᶠ p in 𝓝 (y 0), ∀ y' ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
        y' 0 = p → y' = y) (E₀ : ℝ) :
    ∃ C, ∀ ⦃L : Puncture → ℝ⦄ ⦃u : ℝ × ℝ → M⦄,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u thricePuncturedSphereReal →
      (∀ z (hz : z ∈ thricePuncturedSphereReal),
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ L
            ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u z))
          (σ.perturbedMFDeriv
            (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x
              Complex.I) u z).toLinearMap) →
      ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x Complex.I)
        u z) ≤ ENNReal.ofReal E₀ →
      ∀ R, 3 ≤ R → ‖∫ z in equivRealProdCLM.symm ⁻¹' truncation R ∩
          {z | 3 < (positiveEndCoord q z).1},
        φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]‖ ≤ C := by
  have : IsManifold I 1 M := IsManifold.of_le (n := (⊤ : ℕ∞)) (by simp)
  have hGs₁ (q : Puncture) := (hGs q).of_le (show (1 : WithTop ℕ∞) ≤ 3 by norm_num)
  have hHs₁ (q : Puncture) := (hHs q).of_le (show (1 : WithTop ℕ∞) ≤ 3 by norm_num)
  obtain ⟨C, hC⟩ := h₀.exists_forall_norm_rectangleIntegral_le_neck_pantsContinuation (hJ₁ := hJ₁)
    (hJ₂ := hJ₂) hφ hdφ q hJ₁p hJ₂p hJ₁s hJ₂s (hG q) (hH q) (hGs q) (hHs q) hisoG hisoH E₀
  refine ⟨C, fun L u hu hfl hE R hR ↦ ?_⟩
  have hu₁ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal := hu.of_le (by norm_num)
  have hud := hu₁.mdifferentiableOn one_ne_zero
  have hS (z : ℝ × ℝ) (hz : 2 - L q < z.1) :
      positiveEndChart q (z + (L q, 0)) ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal (by rw [Prod.fst_add]; linarith)
  -- The annulus is the part `[3 - L_q, R - L_q] × [0, 1]` of the reading at the neck position.
  rw [← rectangleIntegral_comp_positiveEndChart (hφ.of_le (by norm_num)) hu₁ q zero_le_three hR,
    rectangleIntegral_comp_positiveEndChart_eq_add hu₁ φ q (L q) three_pos hR]
  refine hC (a := 2 - L q) (b := R + 1 - L q)
    (hu.comp ((contDiff_positiveEndChart q _).comp
      (contDiff_id.add contDiff_const)).contMDiff.contMDiffOn fun z hz ↦ hS z hz.1.1)
    (fun s _ t ↦ by simp only [comp_apply, id_eq, Prod.mk_add_mk, add_zero,
      positiveEndChart_add_one])
    (fun z hz ↦ ?_) ?_ _ ⟨by linarith, by linarith⟩ _ ⟨by linarith, by linarith⟩ (by linarith)
  · exact isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_add_neck_pantsContinuation h₀
      J₁ J₂ hJ₁ hJ₂ hJ₁p hJ₂p hG hH hGs₁ hHs₁ (by linarith [hz.1.1])
      ((hud _ (hS z hz.1.1)).mdifferentiableAt
        (isOpen_thricePuncturedSphereReal.mem_nhds (hS z hz.1.1))) (hfl _ _)
  · exact (lintegral_mono_set (prod_mono Ioo_subset_Ioi_self subset_rfl)).trans
      ((σ.setLIntegral_floerEnergyDensity_neck_pantsContinuation_le hG hH hGs₁ hHs₁ (by linarith)
        hud).trans hE)

/-- **Closed two-forms over the pair-of-pants continuation family at bounded energy.** Let `σ` be a
two-form on a closed manifold `M` compatible with a smooth almost complex structure `J₀`. Let `G_q`
and `H_q` be `C³` Hamiltonians of period one, the inner and outer Hamiltonians of the ends, whose
one-periodic orbits are isolated, and let `J₁ q t`, `J₂ q t` be the inner and outer structures,
tamed by `σ`, of period one and jointly `C²` on `ℝ × M`. Then for every closed `C¹` two-form `φ` on
`M` and every `E₀` there is a constant `C` such that `‖∫_{S_R} u^* φ‖ ≤ C` for all neck positions
`L`, all `C³` solutions `u` on `S` of the Floer equation `(du - X_{K_L})^{0,1} = 0` for the
structures `J_L` of the continuation family, of energy at most `E₀`, and all truncations `S_R`. The
constant does not depend on the neck positions, which are arbitrary real numbers. -/
theorem exists_forall_norm_setIntegral_truncation_le_of_floer_pantsContinuation
    (h₀ : σ.Compatible J₀) (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0)
    (hJ₁p : ∀ q, Periodic (J₁ q) 1) (hJ₂p : ∀ q, Periodic (J₂ q) 1)
    (hJ₁s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₁ q p.1).toEndomorphism p.2)))
    (hJ₂s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₂ q p.1).toEndomorphism p.2)))
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry (H q)))
    (hisoG : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (G q t)) 1,
      ∀ᶠ p in 𝓝 (y 0), ∀ y' ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (G q t)) 1,
        y' 0 = p → y' = y)
    (hisoH : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
      ∀ᶠ p in 𝓝 (y 0), ∀ y' ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
        y' 0 = p → y' = y) (E₀ : ℝ) :
    ∃ C, ∀ ⦃L : Puncture → ℝ⦄ ⦃u : ℝ × ℝ → M⦄,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u thricePuncturedSphereReal →
      (∀ z (hz : z ∈ thricePuncturedSphereReal),
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ L
            ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u z))
          (σ.perturbedMFDeriv
            (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x
              Complex.I) u z).toLinearMap) →
      ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x Complex.I)
        u z) ≤ ENNReal.ofReal E₀ →
      ∀ R, ‖∫ z in equivRealProdCLM.symm ⁻¹' truncation R,
        φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]‖ ≤ C := by
  have : IsManifold I 1 M := IsManifold.of_le (n := (⊤ : ℕ∞)) (by simp)
  have hφ₀ : IsSmoothForm I 0 φ := hφ.of_le (by norm_num)
  obtain ⟨C, hC⟩ := h₀.exists_forall_norm_setIntegral_truncation_le_pantsContinuation_of_le
    (hJ₁ := hJ₁) (hJ₂ := hJ₂) hφ₀ hJ₁p hJ₂p hJ₁s hJ₂s hG hH
    (fun q ↦ (hGs q).of_le (by norm_num)) (fun q ↦ (hHs q).of_le (by norm_num)) zero_le_three E₀
  choose C' hC' using fun q ↦ h₀.exists_forall_norm_setIntegral_annulus_le_pantsContinuation
    (hJ₁ := hJ₁) (hJ₂ := hJ₂) hφ hdφ q (hJ₁p q) (hJ₂p q) (hJ₁s q) (hJ₂s q) hG hH hGs hHs (hisoG q)
    (hisoH q) E₀
  refine ⟨max C (C + ∑ q, C' q), fun L u hu hfl hE ↦ ?_⟩
  have hu₁ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal := hu.of_le (by norm_num)
  exact norm_setIntegral_preimage_truncation_le zero_le_three
    (integrableOn_preimage_truncation_apply_mfderiv hφ₀ hu₁) (hC hu₁ hfl hE)
    fun q ↦ hC' q hu hfl hE

end TauCeti.SmoothTwoForm.Compatible
