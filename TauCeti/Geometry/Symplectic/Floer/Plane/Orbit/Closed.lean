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
derivative of `e ∘ v ∘ φ_p` in the end coordinates, and this file supplies it for every `C³`
finite-energy solution on a part `‖w‖ > r` of the plane whose structures are cylindrical on the
end, with end structures `J_∞` of class `C²` in the charts and uniformly tame
(`exists_forall_norm_fderiv_comp_realChart_cylindricalEndLift_le_pssPlanePerturbation`), so that
the loops of such a solution converge along the whole end
(`exists_mem_periodicSolutions_tendstoUniformly_atTop_pssPlanePerturbation_of_cylindrical`).

* **Regularity.** By elliptic regularity of Floer solutions in a manifold
  (`TauCeti.SmoothTwoForm.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv`), `v` is `C³` far out
  on the end, since the data of the plane are `C³` read in the charts of `M`.
* **The half-cylinder at the end.** For the positive plane with a Hamiltonian `G`, beyond some
  height `max a T₀`, the map `v ∘ φ`, for the end lift `φ` of the positive plane, is a
  finite-energy Floer half-cylinder for the cylindrical data `(J_∞, G(t) dt)`
  (`TauCeti.SmoothTwoForm.exists_halfCylinder_comp_realChart_positive`), with `J_∞` of class `C²`
  (`TauCeti.Floer.contDiffOn_almostComplexInChartAt_end`) and uniformly tame since it is the
  restriction of `J` to a circle of the plane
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

* `exists_forall_norm_fderiv_comp_realChart_cylindricalEndLift_le_pssPlanePerturbation`: no
  bubbling at the end of a finite-energy PSS plane with cylindrical structures.
* `exists_mem_periodicSolutions_tendstoUniformly_atTop_pssPlanePerturbation_of_cylindrical`: the
  loops of a `C³` finite-energy PSS plane with cylindrical structures converge along the whole end
  to one nondegenerate orbit.
* `exists_mem_periodicSolutions_tendstoUniformly_atTop_pssPlanePerturbation_of_isBounded`: the
  loops of a finite-energy PSS plane off a bounded set converge along the whole end to one
  nondegenerate orbit, with its finite-set form
  `exists_mem_periodicSolutions_tendstoUniformly_atTop_pssPlanePerturbation_of_finset`.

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

variable {E HM M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ} {e : M → F}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jend : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {T₀ : ℝ} {u : ℝ × ℝ → M}

/-- The derivative bound of
`exists_forall_norm_fderiv_comp_realChart_cylindricalEndLift_le_pssPlanePerturbation`
for the positive plane and an arbitrary Hamiltonian; planes of either sign are reduced to it. -/
private theorem exists_forall_norm_fderiv_comp_realChart_positive_le (hω : ω.IsNondegenerate)
    (hH : Periodic H 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H))
    (hJe : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (hJend : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jend z.2)
      (univ ×ˢ (extChartAt I α).target))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ q, Injective (mvfderiv I e q)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (Jend t x v)) {r : ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u {z | r < ‖Complex.equivRealProdCLM.symm z‖})
    (hfloer : ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap)
    (hE : ∫⁻ z in {z | r < ‖Complex.equivRealProdCLM.symm z‖},
      ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z) ≠ ⊤) :
    ∃ b C : ℝ, ∀ z : ℝ × ℝ, b < z.1 →
      ‖fderiv ℝ (e ∘ u ∘ realChart positive.cylindricalEndLift) z‖ ≤ C := by
  have hHs1 : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H) := hHs.of_le (by norm_num)
  -- Read through the end lift `φ`, the end is a finite-energy Floer half-cylinder on some `s > a`.
  obtain ⟨a, -, hv, hper, hvfl, hvE⟩ := ω.exists_halfCylinder_comp_realChart_positive
    (by norm_num) hH hHs1 hu (fun z ↦ J z (u z)) hfloer hE
  -- Beyond `max a T₀` its structures are the end structures `J_∞(t)`.
  have ha : a ≤ max a T₀ := le_max_left a T₀
  have hsub : Ioi (max a T₀) ×ˢ (univ : Set ℝ) ⊆ Ioi a ×ˢ univ :=
    prod_mono (Ioi_subset_Ioi ha) subset_rfl
  have hvfl' (z : ℝ × ℝ) (hz : z ∈ Ioi (max a T₀) ×ˢ (univ : Set ℝ)) :
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jend z.2 ((u ∘ realChart positive.cylindricalEndLift) z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2)
          (u ∘ realChart positive.cylindricalEndLift) z).toLinearMap := by
    have hJz : J (realChart positive.cylindricalEndLift z) = Jend z.2 :=
      funext fun x ↦ hJe z.1 z.2 x ((le_max_right a T₀).trans hz.1.out.le)
    have h := hvfl z (hsub hz)
    rwa [hJz] at h
  have hX (α : M) : ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ H z.2)
      (univ ×ˢ (extChartAt I α).target) :=
    hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2) (fun _ _ _ ↦
      (hHs.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)).contMDiffAt) α
  obtain ⟨C, hC⟩ := hω.exists_forall_norm_fderiv_comp_le_of_floer hHs1 hH hJend hX he he_inj hde
    hc hJc (hv.mono hsub) (fun s hs ↦ hper s (ha.trans_lt hs)) hvfl'
    (ne_top_of_le_ne_top hvE (lintegral_mono_set (prod_mono (Ioi_subset_Ioi ha) subset_rfl)))
    (lt_add_one (max a T₀))
  exact ⟨max a T₀ + 1, C, fun z hz ↦ hC z hz.le⟩

/-- **No bubbling at the end of a finite-energy PSS plane in a closed manifold.** Let `ω` be a
nondegenerate two-form on a compact boundaryless manifold `M`, and let `𝔎` be the perturbation of
a PSS plane `p` given by a period-one `C³` Hamiltonian `H`. Let the structures `J(z, x)` be
cylindrical on the end, `J(φ(s, t), x) = J_∞(t, x)` for `s ≥ T₀`, where `φ` is the end lift of the
positive plane in real coordinates, with `J_∞` of class `C²` in the charts of `M`. Let `e : M → F`
be a `C¹` injective map with injective differential, with respect to which the end structures are
uniformly tame, `c ‖d e v‖² ≤ ω(v, J_∞(t, x) v)` with `c > 0`.

Let `u` be `C³` on a part `‖w‖ > r` of the plane, solving `(du - X_𝔎)^{0,1} = 0` there for
`J(z, u)`, with finite energy there. Then the derivative of `e ∘ u ∘ φ_p` in the end coordinates
`(s, t)` is bounded on a strip `ε s > b`, where `φ_p` is the end lift `p.cylindricalEndLift` in real
coordinates and `ε = p.endSign`. -/
theorem exists_forall_norm_fderiv_comp_realChart_cylindricalEndLift_le_pssPlanePerturbation
    (hω : ω.IsNondegenerate) (p : PSSPlane) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H))
    (hJe : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (hJend : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jend z.2)
      (univ ×ˢ (extChartAt I α).target))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ q, Injective (mvfderiv I e q)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (Jend t x v)) {r : ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u {z | r < ‖Complex.equivRealProdCLM.symm z‖})
    (hfloer : ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap)
    (hE : ∫⁻ z in {z | r < ‖Complex.equivRealProdCLM.symm z‖},
      ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z) ≠ ⊤) :
    ∃ b C : ℝ, ∀ z : ℝ × ℝ, b < p.endSign * z.1 →
      ‖fderiv ℝ (e ∘ u ∘ realChart p.cylindricalEndLift) z‖ ≤ C := by
  -- The plane `p` is the positive plane for the Hamiltonian `ε H(ε t)`, and its end lift is that
  -- of the positive plane after the dilation `z ↦ ε z`.
  rw [perturbation_eq_positive] at hfloer hE
  obtain ⟨b, C, hC⟩ := exists_forall_norm_fderiv_comp_realChart_positive_le hω
    (p.periodic_endSign_mul hH) (contMDiff_uncurry_const_mul_comp_const_mul p.endSign hHs) hJe
    hJend he he_inj hde hc hJc hu hfloer hE
  refine ⟨b, C, fun z hz ↦ ?_⟩
  have h : e ∘ u ∘ realChart p.cylindricalEndLift =
      fun w ↦ (e ∘ u ∘ realChart positive.cylindricalEndLift) (p.endSign • w) := by
    funext w
    cases p <;> simp [TauCeti.Complex.realChart_apply, cylindricalEndLift_negative]
  rw [h, fderiv_comp_smul, norm_smul, Real.norm_eq_abs, abs_endSign, one_mul]
  exact hC _ (by simpa using hz)

/-- **Convergence of the end of a finite-energy PSS plane in a closed manifold to a nondegenerate
orbit, for cylindrical structures.** Let `ω` be a nondegenerate two-form on a compact boundaryless
manifold `M`, and let `𝔎` be the perturbation of a PSS plane `p` given by a period-one `C³`
Hamiltonian `H`, all of whose one-periodic orbits `x` are nondegenerate. Let the structures
`J(z, x)` be cylindrical on the end, `J(φ(s, t), x) = J_∞(t, x)` for `s ≥ T₀`, where `φ` is the end
lift of the positive plane in real coordinates, with `J_∞` of class `C²` in the charts of `M`. Let
`e : M → F` be a `C¹` injective map with injective differential into a finite-dimensional normed
space, with respect to which the end structures are uniformly tame,
`c ‖d e v‖² ≤ ω(v, J_∞(t, x) v)` with `c > 0`.

Let `u` be `C³` on a part `‖w‖ > r` of the plane, solving `(du - X_𝔎)^{0,1} = 0` there for
`J(z, u)`, with finite energy there. Then the loops `ℓ_R(t) = u(φ_p(ε R + i t))`, where `φ_p` is
the end lift `p.cylindricalEndLift` and `ε = p.endSign`, converge as `R → ∞` to a single
one-periodic orbit `x` of the Hamiltonian vector field, pointwise in `M` and uniformly after
applying `e`. No bound on the derivative of `u` is assumed. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_atTop_pssPlanePerturbation_of_cylindrical
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) (p : PSSPlane) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H))
    (hJe : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (hJend : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jend z.2)
      (univ ×ˢ (extChartAt I α).target))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ q, Injective (mvfderiv I e q)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (Jend t x v))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1)
        (x 0)) {r : ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u {z | r < ‖Complex.equivRealProdCLM.symm z‖})
    (hfloer : ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap)
    (hE : ∫⁻ z in {z | r < ‖Complex.equivRealProdCLM.symm z‖},
      ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z) ≠ ⊤) :
    ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      TendstoUniformly (fun R t ↦ e (u (Complex.equivRealProdCLM
        (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I))))) (e ∘ x) atTop ∧
      ∀ t, Tendsto (fun R ↦ u (Complex.equivRealProdCLM
        (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x t)) := by
  obtain ⟨b, C, hC⟩ :=
    hω.exists_forall_norm_fderiv_comp_realChart_cylindricalEndLift_le_pssPlanePerturbation p hH
      hHs hJe hJend he he_inj hde hc hJc hu hfloer hE
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  -- Beyond the circle `‖w‖ = exp (2π T₀)` the structures are the end structures.
  have hsub : {z : ℝ × ℝ | max r (Real.exp (2 * π * T₀)) < ‖Complex.equivRealProdCLM.symm z‖} ⊆
      {z | r < ‖Complex.equivRealProdCLM.symm z‖} := fun _ hz ↦
    mem_ofPred.2 ((le_max_left _ _).trans_lt (mem_ofPred.1 hz))
  refine hω.exists_mem_periodicSolutions_tendstoUniformly_atTop_pssPlanePerturbation p hH
    (hHs.of_le (by norm_num)) he he_inj hde ((hu.of_le (by norm_num)).mono hsub)
    (fun z ↦ J z (u z)) hc (fun z hz v ↦ ?_) (fun z hz ↦ hfloer z (hsub hz))
    (ne_top_of_le_ne_top hE (lintegral_mono_set hsub)) (fun z hz _ ↦ hC z hz) hnd
  obtain ⟨⟨s, t⟩, hst, -, rfl⟩ :=
    positive.exists_realChart_cylindricalEndLift_eq ((le_max_right r _).trans_lt hz)
  rw [endSign_positive, one_mul] at hst
  simp only [hJe s t _ hst.le]
  exact hJc t _ v

/-- **Convergence of the end of a finite-energy PSS plane off a bounded set, in a closed
manifold.** Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, and let `𝔎`
be the perturbation of a PSS plane `p` given by a period-one `C⁴` Hamiltonian `H`, all of whose
one-periodic orbits are nondegenerate. Let `J(z, x)` be structures on the tangent spaces of `M`,
tamed by `ω` and `C³` read in the chart at every point of `M`, which far out on the end are
structures `J_∞(t, x)` in the end coordinates: `J(φ(s, t), x) = J_∞(t, x)` for `s ≥ T₀`, where `φ`
is the end lift of the positive plane in real coordinates. Let `e : M → F` be a `C¹` injective map
with injective differential into a finite-dimensional normed space.

Let `u` be `C¹` off a bounded set `Z` of the plane, solving `(du - X_𝔎)^{0,1} = 0` there for
`J(z, u)`, with finite energy off `Z`. Then the loops `ℓ_R(t) = u(φ_p(ε R + i t))`, where `φ_p` is
the end lift `p.cylindricalEndLift` and `ε = p.endSign`, converge as `R → ∞` to a single
one-periodic orbit `x` of the Hamiltonian vector field, pointwise in `M` and uniformly after
applying `e`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_atTop_pssPlanePerturbation_of_isBounded
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) (p : PSSPlane) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1)
        (x 0))
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hJe : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ q, Injective (mvfderiv I e q))
    {Z : Set (ℝ × ℝ)} (hZ : Bornology.IsBounded Z) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u Zᶜ)
    (hfloer : ∀ z ∈ Zᶜ,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap)
    (hE : ∫⁻ z in Zᶜ, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤) :
    ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      TendstoUniformly (fun R t ↦ e (u (Complex.equivRealProdCLM
        (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I))))) (e ∘ x) atTop ∧
      ∀ t, Tendsto (fun R ↦ u (Complex.equivRealProdCLM
        (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x t)) := by
  -- Beyond a radius `r` exceeding `Z` the solution is a finite-energy Floer solution.
  obtain ⟨r, hr⟩ := isBounded_iff_forall_norm_le.1
    ((ContinuousLinearMap.lipschitzWith
      (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)).isBounded_image hZ)
  have hsub : {z : ℝ × ℝ | r < ‖Complex.equivRealProdCLM.symm z‖} ⊆ Zᶜ := fun z hz hzZ ↦
    (hr _ (mem_image_of_mem _ hzZ)).not_gt hz
  -- There the solution is as regular as its data, so it is `C³`.
  have hX (w : ℂ) (α : M) : ContDiffOn ℝ 3 (ω.hamiltonianVectorFieldInChartAt α
      fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x w)
      ({z : ℝ × ℝ | r < ‖Complex.equivRealProdCLM.symm z‖} ×ˢ (extChartAt I α).target) :=
    hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 3)
      (fun _ _ _ ↦ (contMDiff_uncurry_perturbation (p := p) hH hHs w).contMDiffAt) α
  have hu3 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u {z | r < ‖Complex.equivRealProdCLM.symm z‖} :=
    ω.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv
      (isOpen_lt continuous_const (continuous_norm.comp Complex.equivRealProdCLM.symm.continuous))
      (fun α ↦ (hJ α).mono (prod_mono (subset_univ _) subset_rfl)) (hX 1) (hX Complex.I)
      (hu.mono hsub) fun z hz ↦ hfloer z (hsub hz)
  -- The end structures are those on a circle of the end, so they are `C²` in the charts and
  -- uniformly tame.
  have hJend (α : M) : ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jend z.2)
      (univ ×ˢ (extChartAt I α).target) :=
    contDiffOn_almostComplexInChartAt_uncurry_const
      (contDiffOn_almostComplexInChartAt_end ((hJ α).of_le (by norm_num)) hJe)
      fun _ hq ↦ ⟨mem_univ _, hq.2⟩
  obtain ⟨c, hc, hJc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_end
    (fun α ↦ (hJ α).continuousOn) hJt hJe he
  have hJc' (t : ℝ) (x : M) (v : TangentSpace I x) :
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (Jend t x v) := by
    rw [← hJe (T₀ + 1) t x (by linarith)]
    exact hJc _ (exp_lt_norm_realChart_positive (by simp)) x v
  exact hω.exists_mem_periodicSolutions_tendstoUniformly_atTop_pssPlanePerturbation_of_cylindrical
    p hH (hHs.of_le (by norm_num)) hJe hJend he he_inj hde hc hJc' hnd hu3
    (fun z hz ↦ hfloer z (hsub hz)) (ne_top_of_le_ne_top hE (lintegral_mono_set hsub))

/-- **Convergence of the end of a finite-energy PSS plane punctured at finitely many points, in a
closed manifold.** Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, and
let `𝔎` be the perturbation of a PSS plane `p` given by a period-one `C⁴` Hamiltonian `H`, all of
whose one-periodic orbits are nondegenerate. Let `J(z, x)` be structures on the tangent spaces of
`M`, tamed by `ω` and `C³` read in the chart at every point of `M`, which far out on the end are
structures `J_∞(t, x)` in the end coordinates: `J(φ(s, t), x) = J_∞(t, x)` for `s ≥ T₀`, where `φ`
is the end lift of the positive plane in real coordinates. Let `e : M → F` be a `C¹` injective map
with injective differential into a finite-dimensional normed space.

Let `u` be `C¹` off a finite set `Z` of the plane, solving `(du - X_𝔎)^{0,1} = 0` there for
`J(z, u)`, with integrable energy density there. Then the loops `ℓ_R(t) = u(φ_p(ε R + i t))`, where
`φ_p` is the end lift `p.cylindricalEndLift` and `ε = p.endSign`, converge as `R → ∞` to a single
one-periodic orbit `x` of the Hamiltonian vector field, pointwise in `M` and uniformly after
applying `e`. This is the special case of
`exists_mem_periodicSolutions_tendstoUniformly_atTop_pssPlanePerturbation_of_isBounded` for a
finite set `Z`. Such maps are the limits of sequences of PSS planes off their bubbling points. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_atTop_pssPlanePerturbation_of_finset
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) (p : PSSPlane) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1)
        (x 0))
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hJe : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ q, Injective (mvfderiv I e q))
    {Z : Finset (ℝ × ℝ)} (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u (↑Z)ᶜ)
    (hfloer : ∀ z ∈ (↑Z : Set (ℝ × ℝ))ᶜ,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u) (↑Z)ᶜ) :
    ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      TendstoUniformly (fun R t ↦ e (u (Complex.equivRealProdCLM
        (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I))))) (e ∘ x) atTop ∧
      ∀ t, Tendsto (fun R ↦ u (Complex.equivRealProdCLM
        (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x t)) :=
  hω.exists_mem_periodicSolutions_tendstoUniformly_atTop_pssPlanePerturbation_of_isBounded p hH hHs
    hnd hJ hJt hJe he he_inj hde Z.finite_toSet.isBounded hu hfloer hint.setLIntegral_lt_top.ne

end TauCeti.SmoothTwoForm.IsNondegenerate
