/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Orbit.Manifold
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Closed
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity

/-!
# The end of a finite-energy PSS plane in a closed manifold converges to one orbit

Let `ω` be a nondegenerate two-form on a closed manifold `M`, such as a closed symplectic
manifold, and let `𝔎` be the perturbation of a PSS plane `p` given by a period-one Hamiltonian `H`
all of whose one-periodic orbits are nondegenerate. Let `J(z, x)` be structures on the tangent
spaces of `M`, tamed by `ω`, which far out on the end are structures `J_∞(t, x)` in the end
coordinates: `J(φ(s, t), x) = J_∞(t, x)` for `s ≥ T₀`, where `φ` is the end lift of the positive
plane in real coordinates. Let `v` be `C¹` off a bounded set `Z` of the plane, solving
`(dv - X_𝔎)^{0,1} = 0` there for `J(z, v)`, with finite energy off `Z`. This is the situation of the
limit of a sequence of PSS planes off its finite set of bubbling points.

Such a `v` breaks off a one-periodic orbit along some sequence of circles going to the end
(`exists_mem_periodicSolutions_tendstoUniformly_pssPlanePerturbation_of_isBounded` in
`TauCeti.Geometry.Symplectic.Floer.Plane.Orbit.Manifold`). This file proves that for data a little
more regular, `H` of class `C⁴` and `J` of class `C³` read in the charts of `M`, the loops
`t ↦ v(φ_p(ε R + i t))`, where `φ_p` is the end lift `p.cylindricalEndLift` and `ε = p.endSign`,
converge as `R → ∞` to a single nondegenerate orbit, pointwise in `M` and uniformly after applying
an injective immersion `e : M → F` such as the Whitney embedding
(`exists_mem_periodicSolutions_tendstoUniformly_atTop_pssPlanePerturbation_of_isBounded` in
`TauCeti.SmoothTwoForm.IsNondegenerate`). The end orbit of `v` is therefore well defined, which is
what matching the end of a limit plane with the Floer cylinders breaking off it requires.

The convergence theorem for the end of a PSS plane
(`exists_mem_periodicSolutions_tendstoUniformly_atTop_pssPlanePerturbation`) needs a bound on the
derivative of `e ∘ v ∘ φ_p` in the end coordinates, and this file supplies it.

* **Regularity.** By elliptic regularity of Floer solutions in a manifold
  (`TauCeti.SmoothTwoForm.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv`), `v` is `C³` far out
  on the end, since the data of the plane are `C³` read in the charts of `M`.
* **The half-cylinder at the end.** For the positive plane with a Hamiltonian `G`, beyond the
  height `max 2 T₀`, the map `v ∘ φ`, for the end lift `φ` of the positive plane, is a
  finite-energy Floer half-cylinder for the cylindrical data `(J_∞, G(t) dt)`
  (`isComplexLinearMap_perturbedMFDeriv_comp_realChart_positive`,
  `setLIntegral_floerEnergyDensity_comp_realChart_positive_le`), with `J_∞` uniformly tame since
  it is the restriction of `J` to a circle of the plane
  (`IsNondegenerate.exists_pos_forall_mul_norm_mvfderiv_sq_le_end`). On a closed manifold such a
  half-cylinder has bounded derivative
  (`IsNondegenerate.exists_forall_norm_fderiv_comp_le_of_floer`): no bubbling occurs along a
  finite-energy end.
* **Planes of either sign.** The plane `p` is the positive plane for the Hamiltonian
  `G(t) = ε H(ε t)` (`TauCeti.Floer.PSSPlane.perturbation_eq_positive`), and its end lift is that
  of the positive plane after the dilation `z ↦ ε z`
  (`TauCeti.Floer.PSSPlane.cylindricalEndLift_negative`), so the bound for the positive plane
  transfers.

## Main results

* `exists_mem_periodicSolutions_tendstoUniformly_atTop_pssPlanePerturbation_of_isBounded`: the
  loops of a finite-energy PSS plane off a bounded set converge along the whole end to one
  nondegenerate orbit.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  asymptotics of the perturbed planes of the PSS maps.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on finite-energy Floer trajectories and their limits.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Appendix B
  (elliptic regularity) and Section 4.6 (bubbling off finitely many points).
-/

public section

open Set Real Function MeasureTheory Filter
open TauCeti.Complex (realChart contDiff_realChart)
open scoped Topology Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer Floer.PSSPlane

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] {ω : SmoothTwoForm I M}
  {H : ℝ → M → ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F}

omit [I.Boundaryless] [CompactSpace M] in
/-- Structures `J(z, x)` that are cylindrical on the end of the plane beyond the height `T₀`,
`J(φ(s, t), x) = J_∞(t, x)` for `s ≥ T₀` where `φ` is the end lift of the positive plane, have
structures at infinity `J_∞` that are as regular in the charts of `M` as `J`: they are the
structures of the circle of height `T₀`. -/
private theorem contDiffOn_almostComplexInChartAt_end {n : WithTop ℕ∞}
    (hJ : ∀ α, ContDiffOn ℝ n (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    {T₀ : ℝ} {Jend : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (α : M) :
    ContDiffOn ℝ n (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jend z.2)
      (univ ×ˢ (extChartAt I α).target) := by
  refine ((hJ α).comp (f := fun q : (ℝ × ℝ) × E ↦
    (realChart positive.cylindricalEndLift (T₀, q.1.2), q.2))
    (((contDiff_realChart positive.contDiff_cylindricalEndLift).comp
      (contDiff_const.prodMk (contDiff_snd.comp contDiff_fst))).prodMk contDiff_snd).contDiffOn
      fun q (hq : q ∈ univ ×ˢ (extChartAt I α).target) ↦ ⟨mem_univ _, hq.2⟩).congr
    fun ⟨z, y⟩ _ ↦ ?_
  have hz : J (realChart positive.cylindricalEndLift (T₀, z.2)) = Jend z.2 :=
    funext fun x ↦ hJe _ _ x le_rfl
  ext w
  simp only [comp_apply, almostComplexInChartAt_apply, hz]

/-- **A bounded derivative along the end of the positive plane.** Let `J(z, x)` be structures that
are `C²` read in the charts of the closed manifold `M`, tamed by `ω` and cylindrical on the end
beyond the height `T₀`, and let `G` be a period-one `C³` Hamiltonian. If `v` is `C³` on a part
`‖w‖ > r` of the positive plane, solving the Floer equation there for the datum of `G` and the
structures `J(z, v)`, with finite energy there, then the derivative of `e ∘ v ∘ φ` is bounded on
a half-cylinder `s > b` of the end, for the end lift `φ` of the positive plane. -/
private theorem exists_forall_norm_fderiv_comp_realChart_positive_le (hω : ω.IsNondegenerate)
    {G : ℝ → M → ℝ} (hG : Periodic G 1) (hGs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry G))
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x)) {T₀ : ℝ}
    {Jend : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ q, Injective (mvfderiv I e q))
    {r : ℝ} {v : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 v {z | r < ‖Complex.equivRealProdCLM.symm z‖})
    (hvfl : ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
        (ω.perturbedMFDeriv
          (fun z x ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) x Complex.I)
          v z).toLinearMap)
    (hE : ∫⁻ z in {z | r < ‖Complex.equivRealProdCLM.symm z‖},
      ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) x Complex.I)
        v z) ≠ ⊤) :
    ∃ b C : ℝ, ∀ z : ℝ × ℝ, b < z.1 →
      ‖fderiv ℝ (e ∘ v ∘ realChart positive.cylindricalEndLift) z‖ ≤ C := by
  have hφ : ContDiff ℝ 3 (realChart positive.cylindricalEndLift) :=
    contDiff_realChart positive.contDiff_cylindricalEndLift
  -- Beyond a height `a ≥ max 2 T₀`, the end lies in the part `‖w‖ > r` of the plane.
  obtain ⟨a, ha, hsub⟩ := exists_le_exp_lt_norm_subset (max 2 T₀) r
  have hmem {z : ℝ × ℝ} (hz : a < z.1) :
      r < ‖Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift z)‖ :=
    hsub (exp_lt_norm_realChart_positive hz)
  have hG1 := hGs.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  -- The structures at infinity are those of the circle of height `T₀`, so they are uniformly
  -- tame.
  obtain ⟨c, hc, hJc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_end
    (fun α ↦ (hJ α).continuousOn) hJt hJe he
  have hJendc (t : ℝ) (x : M) (w : TangentSpace I x) :
      c * ‖mvfderiv I e x w‖ ^ 2 ≤ hω.symplecticFormAt x w (Jend t x w) := by
    rw [← hJe (T₀ + 1) t x (by linarith)]
    exact hJc _ (exp_lt_norm_realChart_positive (by simp)) x w
  have hXG (α : M) : ContDiffOn ℝ 2
      (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ G z.2)
      (univ ×ˢ (extChartAt I α).target) :=
    hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2) (U := univ) (fun _ _ _ ↦
      (hGs.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)).contMDiffAt) α
  -- On the half-cylinder `s > a`, `v ∘ φ` is a finite-energy Floer solution for `(J_∞, G(t) dt)`.
  have hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (v ∘ realChart positive.cylindricalEndLift)
      (Ioi a ×ˢ univ) :=
    hv.comp hφ.contMDiff.contMDiffOn fun z hz ↦ hmem hz.1
  have hud : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I v
      {z | Real.exp (2 * π * a) < ‖Complex.equivRealProdCLM.symm z‖} :=
    (hv.mono hsub).mdifferentiableOn (by norm_num)
  have hfl (z : ℝ × ℝ) (hz : z ∈ Ioi a ×ˢ (univ : Set ℝ)) :
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jend z.2 ((v ∘ realChart positive.cylindricalEndLift) z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ G w.2)
          (v ∘ realChart positive.cylindricalEndLift) z).toLinearMap := by
    have h := ω.isComplexLinearMap_perturbedMFDeriv_comp_realChart_positive hG hG1
      ((le_max_left _ _).trans (ha.trans hz.1.le))
      (hud.mdifferentiableAt ((isOpen_lt continuous_const (by fun_prop)).mem_nhds
        (exp_lt_norm_realChart_positive hz.1))) (hvfl _ (hmem hz.1))
    rwa [hJe z.1 z.2 _ ((le_max_right _ _).trans (ha.trans hz.1.le))] at h
  have hEu := ((ω.setLIntegral_floerEnergyDensity_comp_realChart_positive_le hG hG1
    ((le_max_left _ _).trans ha) hud).trans_lt
      ((lintegral_mono_set hsub).trans_lt hE.lt_top)).ne
  -- No bubbling along a finite-energy end bounds the derivative.
  obtain ⟨C, hC⟩ := hω.exists_forall_norm_fderiv_comp_le_of_floer hG1 hG
    (contDiffOn_almostComplexInChartAt_end hJ hJe) hXG he he_inj hde
    hc hJendc hu (fun s _ ↦ periodic_comp_realChart_cylindricalEndLift _ v s) hfl hEu
    (lt_add_one a)
  exact ⟨a + 1, C, fun z hz ↦ hC z hz.le⟩

/-- **A bounded derivative along the end of a PSS plane.** Under the hypotheses of
`exists_forall_norm_fderiv_comp_realChart_positive_le` for a PSS plane `p` of either sign and a
period-one `C³` Hamiltonian `H`, the derivative of `e ∘ v ∘ φ_p` is bounded on a part `ε s > b` of
the end, for the end lift `φ_p` of `p` and its sign `ε`. -/
private theorem exists_forall_norm_fderiv_comp_realChart_le (hω : ω.IsNondegenerate)
    (p : PSSPlane) (hH : Periodic H 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H))
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x)) {T₀ : ℝ}
    {Jend : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ q, Injective (mvfderiv I e q))
    {r : ℝ} {v : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 v {z | r < ‖Complex.equivRealProdCLM.symm z‖})
    (hvfl : ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
        (ω.perturbedMFDeriv
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          v z).toLinearMap)
    (hE : ∫⁻ z in {z | r < ‖Complex.equivRealProdCLM.symm z‖},
      ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        v z) ≠ ⊤) :
    ∃ b C : ℝ, ∀ z : ℝ × ℝ, b < p.endSign * z.1 →
      ‖fderiv ℝ (e ∘ v ∘ realChart p.cylindricalEndLift) z‖ ≤ C := by
  -- The plane `p` is the positive plane for the Hamiltonian `ε H(ε t)`, and its end lift is that
  -- of the positive plane after the dilation `z ↦ ε z`.
  rw [perturbation_eq_positive] at hvfl hE
  obtain ⟨b, C, hC⟩ := exists_forall_norm_fderiv_comp_realChart_positive_le hω
    (p.periodic_endSign_mul hH) (contMDiff_uncurry_const_mul_comp_const_mul p.endSign hHs) hJ hJt
    hJe he he_inj hde hv hvfl hE
  refine ⟨b, C, fun z hz ↦ ?_⟩
  have h : e ∘ v ∘ realChart p.cylindricalEndLift =
      fun w ↦ (e ∘ v ∘ realChart positive.cylindricalEndLift) (p.endSign • w) := by
    funext w
    cases p <;> simp [TauCeti.Complex.realChart_apply, cylindricalEndLift_negative]
  rw [h, fderiv_comp_smul, norm_smul, Real.norm_eq_abs, abs_endSign, one_mul]
  exact hC _ (by simpa using hz)

/-- **Convergence of the end of a finite-energy PSS plane in a closed manifold to a nondegenerate
orbit.** Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, and let `𝔎` be
the perturbation of a PSS plane `p` given by a period-one `C⁴` Hamiltonian `H`, all of whose
one-periodic orbits `x` are nondegenerate: `x 0` is a nondegenerate fixed point of the time-one
map. Let `J(z, x)` be structures on the tangent spaces of `M`, tamed by `ω` and `C³` read in the
chart at every point of `M`, which far out on the end are structures `J_∞(t, x)` in the end
coordinates: `J(φ(s, t), x) = J_∞(t, x)` for `s ≥ T₀`, where `φ` is the end lift of the positive
plane in real coordinates. Let `e : M → F` be an injective `C¹` map with injective differential
into a finite-dimensional normed space, such as a Whitney embedding. Let `v` be `C¹` off a bounded
set `Z` of the plane, solving `(dv - X_𝔎)^{0,1} = 0` there for `J(z, v)`, with finite energy off
`Z`. Then the loops `t ↦ v(φ_p(ε R + i t))`, where `φ_p` is the end lift `p.cylindricalEndLift` and
`ε = p.endSign`, converge as `R → ∞` to a single one-periodic orbit `x` of the Hamiltonian vector
field of `H`, pointwise in `M` and uniformly after applying `e`. This applies to the limits of PSS
planes, which are such solutions off their finite sets of bubbling points. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_atTop_pssPlanePerturbation_of_isBounded
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) (p : PSSPlane) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1)
        (x 0))
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x)) {T₀ : ℝ}
    {Jend : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ q, Injective (mvfderiv I e q)) {Z : Set (ℝ × ℝ)} (hZ : Bornology.IsBounded Z)
    {v : ℝ × ℝ → M} (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v Zᶜ)
    (hvfl : ∀ y ∈ Zᶜ, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
      (ω.perturbedMFDeriv (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) v
        y).toLinearMap)
    (hE : ∫⁻ z in Zᶜ, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) v z) ≠ ⊤) :
    ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      TendstoUniformly (fun R t ↦ e (v (Complex.equivRealProdCLM
        (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I))))) (e ∘ x) atTop ∧
      ∀ t, Tendsto (fun R ↦ v (Complex.equivRealProdCLM
        (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x t)) := by
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  obtain ⟨c, hc, hJc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_end
    (fun α ↦ (hJ α).continuousOn) hJt hJe he
  -- Beyond a radius `r` exceeding `Z` and the circle `‖w‖ = exp (2π T₀)`, the map `v` is a
  -- finite-energy Floer solution for uniformly tame structures.
  obtain ⟨r₀, hr₀⟩ := isBounded_iff_forall_norm_le.1
    ((ContinuousLinearMap.lipschitzWith
      (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)).isBounded_image hZ)
  set r := max r₀ (Real.exp (2 * π * T₀))
  set U := {z : ℝ × ℝ | r < ‖Complex.equivRealProdCLM.symm z‖}
  have hsub : U ⊆ Zᶜ := fun z hz hzZ ↦
    (hr₀ _ (mem_image_of_mem _ hzZ)).not_gt ((le_max_left _ _).trans_lt hz)
  have hEU := ne_top_of_le_ne_top hE (lintegral_mono_set hsub)
  -- By elliptic regularity, `v` is `C³` there.
  have hv3 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 v U :=
    ω.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv (ℓ := 3)
      (isOpen_lt continuous_const (by fun_prop))
      (fun α ↦ (hJ α).mono (prod_mono (subset_univ _) subset_rfl))
      (fun α ↦ (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 3) (U := univ)
        (fun _ _ _ ↦ (contMDiff_uncurry_perturbation (p := p) hH hHs 1).contMDiffAt) α).mono
          (prod_mono (subset_univ _) subset_rfl))
      (fun α ↦ (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 3) (U := univ)
        (fun _ _ _ ↦ (contMDiff_uncurry_perturbation (p := p) hH hHs Complex.I).contMDiffAt)
          α).mono (prod_mono (subset_univ _) subset_rfl))
      (hv.mono hsub) fun z hz ↦ hvfl z (hsub hz)
  -- So the derivative of `e ∘ v ∘ φ_p` is bounded far out on the end.
  obtain ⟨b, C, hC⟩ := exists_forall_norm_fderiv_comp_realChart_le hω p hH
    (hHs.of_le (by norm_num)) (fun α ↦ (hJ α).of_le (by norm_num)) hJt hJe he he_inj hde hv3
    (fun z hz ↦ hvfl z (hsub hz)) hEU
  exact hω.exists_mem_periodicSolutions_tendstoUniformly_atTop_pssPlanePerturbation p hH
    (hHs.of_le (by norm_num)) he he_inj hde (hv.mono hsub) (fun z ↦ J z (v z)) hc
    (fun z hz ↦ hJc z ((le_max_right _ _).trans_lt hz) (v z)) (fun z hz ↦ hvfl z (hsub hz)) hEU
    (fun z hz _ ↦ hC z hz) hnd

end TauCeti.SmoothTwoForm.IsNondegenerate
