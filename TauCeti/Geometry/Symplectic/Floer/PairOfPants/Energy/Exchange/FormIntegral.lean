/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Manifold
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Recentring
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange
import TauCeti.Geometry.Symplectic.Floer.Compactness.FormIntegral
import TauCeti.Geometry.Symplectic.Floer.Manifold.Germ
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Exchange.Closed
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.OffFinset
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.FormIntegral

/-!
# Closed two-forms over the input-exchange family at bounded energy

Graded commutativity of the pair-of-pants product is proved with the input-exchange family
`K_c = TauCeti.Floer.exchangePerturbation H c`, `0 ≤ c ≤ 1`, of perturbation data on the pair of
pants `S = ℂ ∖ {0, 1}`, whose output end is the end at `∞` recentred at `c`. The class of a member
`u` of the family relative to caps of its asymptotic orbits is that of `u ∘ Φ_c`, for the
diffeomorphism `Φ_c = TauCeti.Floer.exchangeMap c` of `S` that recentres the output end. This file
shows that the energy of `u` controls the integral of every closed two-form `φ` along `u ∘ Φ_c`,
uniformly in the parameter: for a compact set `C ⊆ [0, 1]` of parameters and every `E` there is a
constant `B` with `‖∫_{S_R} (u ∘ Φ_c)^* φ‖ ≤ B` for all `c ∈ C`, all solutions `u` of the Floer
equation of `K_c` of energy at most `E` and all truncations `S_R` of `S`.

The map `u ∘ Φ_c` does not solve a Floer equation on `S`, since `Φ_c` is not holomorphic, so the
bound for a single pair of pants
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_setIntegral_truncation_le_of_floer`) does
not apply to it. Instead the two parts of a truncation are treated separately.

* On a fixed truncation `S_T` the integral is that of `u^* φ` over `Φ_c(S_T)`. The pairs `(c, z)`
  with `c ∈ C` and `z ∈ Φ_c(S_T)` form a compact subset of `C × S`, over which the integral is
  bounded in terms of the energy of `u`, uniformly in `c`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_setIntegral_le_of_floer_of_isCompact`).
* Beyond `S_T` the map `Φ_c` is the identity on the input ends and the translation by `c` on the
  output end. So `u ∘ Φ_c` solves there the Floer equation of the end data, which do not depend on
  `c`, and its integrals over the annuli of the ends are bounded independently of their length
  (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_setIntegral_annulus_le_of_floer`).

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `exists_forall_norm_setIntegral_comp_exchangeMap_le_of_floer`: the integral of a closed
  two-form over the truncations of `u ∘ Φ_c` is bounded in terms of the energy of `u`, uniformly in
  the parameter `c`.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the graded commutativity of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS, 2012,
  Sections 8.1 (the energy of solutions of the inhomogeneous equation) and 12.4 (the pair-of-pants
  product).
-/

public section

open Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
open scoped ENNReal Manifold

namespace TauCeti.SmoothTwoForm

open Floer TauCeti.ThricePuncturedSphere.Puncture

variable {E HM M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I (⊤ : ℕ∞) M]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {ω : SmoothTwoForm I M} {φ : RoughForm I M G 2}
  {H : Puncture → ℝ → M → ℝ}

/-- **A map that agrees with a Floer solution near an end.** Let the perturbation `K` be
`H_q(t) dt` on the end `q` beyond the height `T`, and let `w` solve the Floer equation of `K` and
`J` on an open set `U` that contains the end beyond a height `a ≥ T`, where `J` is `J_q(t)`. If `v`
agrees with `w` near every point of the end beyond `a`, then its reading in the positive end chart
solves the Floer equation of the end data beyond `a`, with energy at most that of `w` over `U`. -/
private theorem isComplexLinearMap_and_setLIntegral_comp_positiveEndChart_of_eventuallyEq
    {q : Puncture} {K : ℂ → M → ℂ →L[ℝ] ℝ} {T a : ℝ}
    (hKH : ∀ w x, T ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {v w : ℝ × ℝ → M} (hw : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I w U) (haT : T ≤ a)
    (haU : ∀ ζ : ℝ × ℝ, a < ζ.1 → positiveEndChart q ζ ∈ U)
    (hJe : ∀ ζ : ℝ × ℝ, a < ζ.1 → J (positiveEndChart q ζ) = Jq ζ.2)
    (hfl : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (w z))
      (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) w z).toLinearMap)
    (hvw : ∀ ζ : ℝ × ℝ, a < ζ.1 → v =ᶠ[𝓝 (positiveEndChart q ζ)] w) :
    (∀ ζ : ℝ × ℝ, a < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (Jq ζ.2 ((v ∘ positiveEndChart q) ζ))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (v ∘ positiveEndChart q) ζ).toLinearMap) ∧
    ∫⁻ z in Ioi a ×ˢ Icc 0 1, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (v ∘ positiveEndChart q) z) ≤
      ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) w z) := by
  have hgerm (ζ : ℝ × ℝ) (hζ : a < ζ.1) :
      v ∘ positiveEndChart q =ᶠ[𝓝 ζ] w ∘ positiveEndChart q :=
    (contDiff_positiveEndChart q 1).continuous.continuousAt.eventually (hvw ζ hζ)
  refine ⟨fun ζ hζ ↦ ω.isComplexLinearMap_perturbedMFDeriv_of_eventuallyEq _ _ (hgerm ζ hζ) ?_, ?_⟩
  · have h := isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart hKH hH hHd
      (haT.trans hζ.le) (hw.mdifferentiableAt (hU.mem_nhds (haU ζ hζ))) (hfl _ (haU ζ hζ))
    rwa [hJe ζ hζ] at h
  · refine (setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Icc)
      fun ζ hζ ↦ ?_).trans_le (setLIntegral_floerEnergyDensity_comp_positiveEndChart_le_of_isOpen q
        hKH hH hHd hU hw haT haU)
    simp only [ω.floerEnergyDensity_congr_of_eventuallyEq _ _ (hgerm ζ hζ.1)]

variable {c : ℝ} {u : ℝ × ℝ → M}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **The ends of a recentred member of the input-exchange family.** Let `u` solve the Floer
equation of the member `K_c` of the input-exchange family, `0 ≤ c ≤ 1`, and of structures `J` that
beyond a height `a ≥ 2` are `J_q(t)` on the input ends and on the output end recentred at `c`. Then
on every end `u ∘ Φ_c` solves the Floer equation of the end data beyond `a`, with energy at most
that of `u`. -/
private theorem isComplexLinearMap_and_setLIntegral_comp_exchangeMap_comp_positiveEndChart
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (hH : ∀ q, Periodic (H q) 1)
    (hHd : ∀ q t, MDifferentiable I 𝓘(ℝ) (H q t))
    {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {a : ℝ} (ha : 2 ≤ a)
    (hJe : ∀ q, q ≠ .inf → ∀ ζ : ℝ × ℝ, a < ζ.1 → J (positiveEndChart q ζ) = Jq q ζ.2)
    (hJe' : ∀ ζ : ℝ × ℝ, a < ζ.1 → J (positiveEndChart .inf ζ + (c, 0)) = Jq .inf ζ.2)
    (hu : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I u thricePuncturedSphereReal)
    (hfl : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap) (q : Puncture) :
    (∀ ζ : ℝ × ℝ, a < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (Jq q ζ.2 (((u ∘ exchangeMap c) ∘ positiveEndChart q) ζ))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        ((u ∘ exchangeMap c) ∘ positiveEndChart q) ζ).toLinearMap) ∧
    ∫⁻ z in Ioi a ×ˢ Icc 0 1, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) ((u ∘ exchangeMap c) ∘ positiveEndChart q) z) ≤
      ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z) := by
  have hmem (q : Puncture) (ζ : ℝ × ℝ) (hζ : a < ζ.1) :
      positiveEndChart q ζ ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal (by linarith)
  rcases eq_or_ne q .inf with rfl | hq
  · -- On the output end `Φ_c` is the translation by `c`, and the translate of `u` solves the Floer
    -- equation of the translated datum on the translate of `S`.
    have hΦ (ζ : ℝ × ℝ) (hζ : a < ζ.1) :
        exchangeMap c =ᶠ[𝓝 (positiveEndChart .inf ζ)] (· + (c, 0)) :=
      exchangeMap_eventuallyEq_add_of_one_lt (by
        rw [fst_positiveEndCoord_positiveEndChart]; linarith)
    have hD (z : ℝ × ℝ) := ω.perturbedMFDeriv_comp_add_right
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u (c, 0) z
    have hE := ω.lintegral_floerEnergyDensity_comp_add_right
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u (c, 0)
      thricePuncturedSphereReal
    simp only [TauCeti.Complex.equivRealProdCLM_symm_add_prodMk_zero] at hD hE
    rw [← hE]
    refine isComplexLinearMap_and_setLIntegral_comp_positiveEndChart_of_eventuallyEq
      (K := fun w x ↦ exchangePerturbation H c (w + c) x) (T := 2) (J := fun z ↦ J (z + (c, 0)))
      (fun w x hw ↦ exchangePerturbation_add_eq_smul_endAngularForm hc₀ hc₁
        (by rwa [endSign_inf, neg_one_mul] at hw) x) (hH _) (hHd _)
      (isOpen_thricePuncturedSphereReal.preimage (continuous_add_const ((c, 0) : ℝ × ℝ)))
      (hu.comp ((contDiff_id.add contDiff_const).contMDiff.mdifferentiable
        one_ne_zero).mdifferentiableOn fun _ hz ↦ hz) ha (fun ζ hζ ↦ ?_) hJe'
      (fun z hz ↦ by rw [hD]; exact hfl _ hz)
      fun ζ hζ ↦ (hΦ ζ hζ).fun_comp u
    rw [mem_preimage, ← (hΦ ζ hζ).eq_of_nhds]
    exact (exchangeMap_mem_thricePuncturedSphereReal_iff
      ((abs_of_nonneg hc₀).trans_le hc₁) _).2 (hmem _ ζ hζ)
  · -- On an input end `Φ_c` is the identity.
    exact isComplexLinearMap_and_setLIntegral_comp_positiveEndChart_of_eventuallyEq (T := 2)
      (fun w x hw ↦ exchangePerturbation_eq_smul_endAngularForm hc₀ hc₁ hq hw x) (hH q) (hHd q)
      isOpen_thricePuncturedSphereReal hu ha (hmem q) (hJe q hq) hfl fun ζ hζ ↦
        (exchangeMap_eventuallyEq_id_of_pos hq (by
          rw [fst_positiveEndCoord_positiveEndChart]; linarith)).fun_comp u

omit [IsManifold I (⊤ : ℕ∞) M] in
/-- **The end structures along circles of the ends.** If structures `J` on `S` are `J_q(t)` beyond
the height `T₀` on the input ends and on the output end recentred at `c`, `0 ≤ c ≤ 1`, then `J_q` is
`J` read along a smooth loop in `S`, a circle of the end `q`. So `J_q` is of period one, tame and as
regular as `J`. -/
private theorem exists_contDiff_periodic_forall_eq_of_cylindrical (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {T₀ : ℝ}
    (hJe : ∀ q, q ≠ .inf → ∀ s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)
    (hJe' : ∀ s t x, T₀ ≤ s → J (positiveEndChart .inf (s, t) + (c, 0)) x = Jq .inf t x)
    (q : Puncture) :
    ∃ g : ℝ → ℝ × ℝ, ContDiff ℝ 2 g ∧ Periodic g 1 ∧ (∀ t, g t ∈ thricePuncturedSphereReal) ∧
      ∀ t x, J (g t) x = Jq q t x := by
  set a := max T₀ 2
  have ha : 2 ≤ a := le_max_right _ _
  have hχ : ContDiff ℝ 2 fun t ↦ positiveEndChart q (a, t) :=
    (contDiff_positiveEndChart q 2).comp (contDiff_const.prodMk contDiff_id)
  have hmem (t : ℝ) : positiveEndChart q (a, t) ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal (by simp only; linarith)
  rcases eq_or_ne q .inf with rfl | hq
  · refine ⟨fun t ↦ positiveEndChart .inf (a, t) + (c, 0), hχ.add contDiff_const,
      fun t ↦ by simp only [positiveEndChart_add_one], fun t ↦ ?_,
      fun t x ↦ hJe' a t x (le_max_left _ _)⟩
    have h := (exchangeMap_eventuallyEq_add_of_one_lt (c := c)
      (y := positiveEndChart .inf (a, t)) (by
        rw [fst_positiveEndCoord_positiveEndChart]; linarith)).eq_of_nhds
    simp only at h ⊢
    rw [← h]
    exact (exchangeMap_mem_thricePuncturedSphereReal_iff
      ((abs_of_nonneg hc₀).trans_le hc₁) _).2 (hmem t)
  · exact ⟨_, hχ, fun t ↦ by simp only [positiveEndChart_add_one], hmem,
      fun t x ↦ hJe q hq a t x (le_max_left _ _)⟩

variable [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M]

/-- **The bound over a fixed truncation, uniformly in the parameter.** Over a compact set `C` of
parameters in `[0, 1]`, the integrals of a continuous two-form over the truncations `S_R`, `R ≤ T`,
of the maps `u ∘ Φ_c`, for solutions `u` of the Floer equation of `K_c` and `J_c` of energy at most
`E₀`, are bounded: they are integrals along `u` over parts of a compact subset of `S`. -/
private theorem IsNondegenerate.exists_forall_norm_setIntegral_comp_exchangeMap_le_of_le
    (hω : ω.IsNondegenerate) (hφ : IsSmoothForm I 0 φ) {C : Set ℝ} (hC : IsCompact C)
    (hC₀₁ : C ⊆ Icc 0 1) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry (H q)))
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContinuousOn (almostComplexInChartAt I α (uncurry J))
      ((C ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target))
    (hJt : ∀ c ∈ C, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hω.symplecticFormAt x).Tames (J c z x)) (E₀ T : ℝ) :
    ∃ B, ∀ c ∈ C, ∀ ⦃u : ℝ × ℝ → M⦄, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal →
      (∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J c z (u z))
          (ω.perturbedMFDeriv
            (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
            u z).toLinearMap) →
      ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≤
          ENNReal.ofReal E₀ →
      ∀ R ≤ T, ‖∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R, φ ((u ∘ exchangeMap c) z)
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ exchangeMap c) z (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ exchangeMap c) z (0, 1)]‖ ≤ B := by
  have habs (c : ℝ) (hc : c ∈ C) : |c| ≤ 1 := (abs_of_nonneg (hC₀₁ hc).1).trans_le (hC₀₁ hc).2
  -- The pairs `(c, z)` with `z ∈ Φ_c(S_T)` form a compact subset of `C × S`.
  set D : Set (ℝ × (ℝ × ℝ)) := (fun p : ℝ × (ℝ × ℝ) ↦ (p.1, exchangeMap p.1 p.2)) ''
    (C ×ˢ (Complex.equivRealProdCLM.symm ⁻¹' truncation T))
  have hD : IsCompact D := (hC.prod (isCompact_preimage_truncation T)).image
    (continuous_fst.prodMk (contDiff_uncurry_exchangeMap (n := 0)).continuous)
  have hDS : D ⊆ C ×ˢ thricePuncturedSphereReal := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨hp.1, (exchangeMap_mem_thricePuncturedSphereReal_iff (habs _ hp.1) _).2
      (preimage_truncation_subset_thricePuncturedSphereReal T hp.2)⟩
  have hX (v : ℂ) (α : M) :=
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt_exchangePerturbation hH hHs v
      α).continuousOn.mono (prod_mono (hDS.trans (prod_mono (subset_univ C) subset_rfl))
        subset_rfl)
  obtain ⟨B, hB⟩ := hω.exists_forall_norm_setIntegral_le_of_floer_of_isCompact hφ hD (hX 1)
    (hX Complex.I) (fun α ↦ (hJ α).mono (prod_mono hDS subset_rfl))
    (fun p hp ↦ hJt _ (hDS hp).1 _ (hDS hp).2) E₀
  refine ⟨B, fun c hc u hu hfl hE R hR ↦ ?_⟩
  set A := Complex.equivRealProdCLM.symm ⁻¹' truncation R
  have hA : IsCompact A := isCompact_preimage_truncation R
  have hAD (z : ℝ × ℝ) (hz : z ∈ exchangeMap c '' A) : (c, z) ∈ D := by
    obtain ⟨y, hy, rfl⟩ := hz
    exact ⟨(c, y), ⟨hc, truncation_mono hR hy⟩, rfl⟩
  have hAS : exchangeMap c '' A ⊆ thricePuncturedSphereReal := fun z hz ↦ (hDS (hAD z hz)).2
  have hΦ : ContDiff ℝ 1 (exchangeMap c) := contDiff_exchangeMap c
  have hud (z : ℝ × ℝ) (hz : z ∈ exchangeMap c '' A) : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z :=
    (hu.contMDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds (hAS hz))).mdifferentiableAt
      one_ne_zero
  -- The integral along `u ∘ Φ_c` over `S_R` is that along `u` over `Φ_c(S_R)`.
  rw [← integral_image_eq_integral_of_eq_abs_det_smul hA.measurableSet
    (injective_exchangeMap (habs c hc)).injOn (fun z _ ↦ hΦ.differentiable one_ne_zero z)
    (g := fun z ↦ φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
    fun z hz ↦ ?_]
  · exact hB (hA.image hΦ.continuous).measurableSet hAD hud (fun z hz ↦ hfl z (hAS hz))
      ((lintegral_mono_set hAS).trans hE)
  · have h := mpullback_comp_apply_eq_det_smul φ (hΦ.differentiable one_ne_zero z).hasFDerivAt
      (hud _ (mem_image_of_mem _ hz))
    rw [abs_of_nonneg (det_fderiv_exchangeMap_nonneg (habs c hc) z)]
    exact ((mpullback_apply_pair (u ∘ exchangeMap c) φ z _ _).symm.trans h).trans
      (congrArg _ (mpullback_apply_pair u φ _ _ _))

/-- **Closed two-forms over the input-exchange family at bounded energy.** Let `ω` be a
nondegenerate two-form on a closed manifold `M`, let `H_q` be `C³` Hamiltonians of period one whose
one-periodic orbits are isolated, and `K_c` the members of their input-exchange family. Let `C` be a
compact set of parameters in `[0, 1]`, and `J_c(z, x)`, for `c ∈ C`, almost complex structures tamed
by `ω` which are `C²` in `(c, z)` over `C × S` and in the charts of `M`, and which beyond the height
`T₀` are structures `J_q(t)` independent of `c` in the positive end chart of every input end and in
that of the output end recentred at `c`. Then for every closed `C¹` two-form `φ` on `M` and every
`E₀` there is a constant `B` such that `‖∫_{S_R} (u ∘ Φ_c)^* φ‖ ≤ B` for every `c ∈ C`, every
solution `u` of the Floer equation `(du - X_{K_c})^{0,1} = 0` for `J_c` on `S` of energy at most
`E₀`, and every truncation `S_R`. Here `Φ_c = TauCeti.Floer.exchangeMap c` recentres the output
end, so the class that `u` spans with caps of its asymptotic orbits is that of `u ∘ Φ_c`. -/
theorem IsNondegenerate.exists_forall_norm_setIntegral_comp_exchangeMap_le_of_floer
    (hω : ω.IsNondegenerate) (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0) {C : Set ℝ}
    (hC : IsCompact C) (hC₀₁ : C ⊆ Icc 0 1) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry (H q)))
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      ((C ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target))
    (hJt : ∀ c ∈ C, ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J c z x))
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ c ∈ C, ∀ q, q ≠ .inf → ∀ s t x, T₀ ≤ s → J c (positiveEndChart q (s, t)) x = Jq q t x)
    (hJe' : ∀ c ∈ C, ∀ s t x, T₀ ≤ s →
      J c (positiveEndChart .inf (s, t) + (c, 0)) x = Jq .inf t x)
    (hiso : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      ∀ᶠ p in 𝓝 (y 0), ∀ y' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
        y' 0 = p → y' = y) (E₀ : ℝ) :
    ∃ B, ∀ c ∈ C, ∀ ⦃u : ℝ × ℝ → M⦄, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u thricePuncturedSphereReal →
      (∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J c z (u z))
          (ω.perturbedMFDeriv
            (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
            u z).toLinearMap) →
      ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≤
          ENNReal.ofReal E₀ →
      ∀ R, ‖∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R, φ ((u ∘ exchangeMap c) z)
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ exchangeMap c) z (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ exchangeMap c) z (0, 1)]‖ ≤ B := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨c₀, hc₀⟩
  · exact ⟨0, fun c hc ↦ hc.elim⟩
  have : IsManifold I 1 M := IsManifold.of_le (n := (⊤ : ℕ∞)) (by simp)
  have habs (c : ℝ) (hc : c ∈ C) : |c| ≤ 1 := (abs_of_nonneg (hC₀₁ hc).1).trans_le (hC₀₁ hc).2
  have hHd (q : Puncture) (t : ℝ) : MDifferentiable I 𝓘(ℝ) (H q t) :=
    ((hHs q).comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable three_ne_zero
  set a := max T₀ 2
  have ha : 2 ≤ a := le_max_right _ _
  obtain ⟨B, hB⟩ := hω.exists_forall_norm_setIntegral_comp_exchangeMap_le_of_le (hφ.of_le
    (by norm_num)) hC hC₀₁ hH hHs (fun α ↦ (hJ α).continuousOn) hJt E₀ (a + 1)
  -- The end structures are those of `J_{c₀}` along circles of the ends at the height `a`.
  choose g hg hgp hgS hgJ using exists_contDiff_periodic_forall_eq_of_cylindrical (hC₀₁ hc₀).1
    (hC₀₁ hc₀).2 (hJe c₀ hc₀) (hJe' c₀ hc₀)
  choose B' hB' using fun q ↦ hω.exists_forall_norm_setIntegral_annulus_le_of_floer hφ hdφ q (hH q)
    (hHs q) (contDiffOn_almostComplexInChartAt_of_contDiff_comp (fun α ↦
      contDiffOn_almostComplexInChartAt_of_uncurry (hJ α) fun p hp ↦ ⟨⟨hc₀, hp.1⟩, hp.2⟩)
      (hg q) (hgS q) (hgJ q))
    (fun t ↦ funext fun x ↦ by rw [← hgJ, ← hgJ, hgp])
    (fun t x ↦ hgJ q t x ▸ hJt c₀ hc₀ _ (hgS q t) x) (hiso q) E₀
  refine ⟨max B (B + ∑ q, B' q), fun c hc u hu hfl hE ↦ ?_⟩
  have hu₁ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal := hu.of_le (by norm_num)
  have hend := isComplexLinearMap_and_setLIntegral_comp_exchangeMap_comp_positiveEndChart
    (hC₀₁ hc).1 (hC₀₁ hc).2 hH hHd ha
    (fun q hq ζ hζ ↦ funext fun x ↦ hJe c hc q hq ζ.1 ζ.2 x ((le_max_left _ _).trans hζ.le))
    (fun ζ hζ ↦ funext fun x ↦ hJe' c hc ζ.1 ζ.2 x ((le_max_left _ _).trans hζ.le))
    (hu₁.mdifferentiableOn one_ne_zero) hfl
  exact norm_setIntegral_preimage_truncation_le (by linarith)
    (integrableOn_preimage_truncation_apply_mfderiv (hφ.of_le (by norm_num))
      (contMDiffOn_comp_exchangeMap (habs c hc) hu₁)) (hB c hc hu₁ hfl hE)
    fun q R hR ↦ hB' q (contMDiffOn_comp_exchangeMap (n := 3) (habs c hc) hu) (by linarith)
      (hend q).1 ((hend q).2.trans hE) (lt_add_one a) hR

end TauCeti.SmoothTwoForm
