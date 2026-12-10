/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.ExponentialDecay.Manifold
public import TauCeti.Geometry.Symplectic.Floer.Plane.Orbit.CapClass
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.SpecialFunctions.Exp.Limits

/-!
# The energy of a Floer PSS plane with a nondegenerate end at cap classes of its orbit

Let `v` be a Floer PSS plane in a closed symplectic manifold `(M, ω)`: a smooth solution of
`(dv - X_K)^{0,1} = 0` on the plane, for the perturbation `K` of a PSS plane `p` of end sign
`ε = ±1` built from a Hamiltonian `H`. The energy identity, the energy cutoff and the action bound
of a PSS plane at cap classes of its asymptotic loop
(`integral_floerEnergyDensity_pssPlanePerturbation_eq_endSign_mul_action_add_area`, in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`, like the theorems below) hold for maps whose end
loops `t ↦ v(φ(ε s + i t))`, for the end lift `φ(z) = exp (2π ε z)`, converge in `C¹`, through a
chart of `M`, to a smooth loop. The PSS maps and the unit of the pair-of-pants product count Floer
planes whose orbit is nondegenerate, and the ends of those converge in this way: this file uses
this to remove the `C¹` hypotheses from the three statements.

**The end in a chart.** Suppose that, on a part `‖w‖ > r` of the end, the plane takes values in a
compact set `B` in the source of a symplectic chart `φ_M` which reads `H` as a smooth `1`-periodic
Hamiltonian `F` whose `1`-periodic orbits in `φ_M(B)` are nondegenerate, and that the almost
complex structure is cylindrical there and read in the chart as a `C²` family. By the exponential
decay of the end (`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_pssPlanePerturbation`)
the end loops, read in the chart, converge in `C¹`, exponentially fast, to the stationary cylinder
over a `1`-periodic orbit `ξ` of `F`. This orbit is smooth, since `F` is
(`TauCeti.SymplecticForm.contDiff_of_hasDerivAt_hamiltonianVectorField`), and stays in the target
of `φ_M`, as a limit of points of the compact set `φ_M(B)`
(`exists_contDiff_forall_eventually_norm_sub_add_norm_fderiv_sub_le_endLoopMap`). The decay is
stated in the end coordinates `(ε s, t)`, and the end loops `TauCeti.Floer.PSSPlane.endLoopMap`
read them at the height `s`: on the negative plane this is the reflection `(s, t) ↦ (-s, t)`, which
does not change the distance of the derivative to that of a stationary cylinder
(`TauCeti.norm_fderiv_comp_neg_fst_sub_snd_smulRight`).

**The energy at cap classes.** Let `γ` be the loop to which the end loops converge, `u` the cap
class of the plane (`TauCeti.Floer.PSSPlane.capClass`) and `κ` any cap class of `γ`. The energy is
`E(v) = ε (A_H(γ, κ) + a(κ -ᵥ u)) - ∫ R_K(v)`, where `A_H` is the capped action
`TauCeti.Floer.SphericalCapClass.action` and `a(κ -ᵥ u)` the area of the class in which the plane
is counted relative to `κ`. With `|H| ≤ B` the energy is at most `ε (A_H(γ, κ) + a(κ -ᵥ u)) + B`,
and if moreover the almost complex structures are tamed by `ω` on the whole plane, then
`-B ≤ ε (A_H(γ, κ) + a(κ -ᵥ u))`. These three statements are, in order,
`integral_floerEnergyDensity_pssPlanePerturbation_eq_endSign_mul_action_add_area_of_cylindrical`,
`integral_floerEnergyDensity_pssPlanePerturbation_le_endSign_mul_action_add_area_add_of_cylindrical`
and `neg_le_endSign_mul_action_add_area_pssPlanePerturbation_of_cylindrical`.

These are the support and compactness bounds of the PSS counts at the cap classes indexing them,
for Floer planes at nondegenerate orbits, as
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CapClass.Nondegenerate` gives them for Floer
pairs of pants.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  planes of the PSS maps, their classes and their energy.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on exponential decay at nondegenerate ends.
-/

public section

open Set Real Function MeasureTheory Filter CategoryTheory AlgebraicTopology HomotopyGroup
open TauCeti.Complex (realChart)
open scoped Topology NNReal _root_.Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer Floer.PSSPlane

-- `ω` names the two-form here, so the `ContDiff` scope, whose notation includes `ω`, is not
-- opened, and smoothness `∞` is written out.
variable {E G V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω₀ : SymplecticForm V} {H' : ℝ → V → ℝ}

section End

variable {M : Type*} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ} {u : ℝ × ℝ → M} {B : Set M} {r : ℝ}

omit [FiniteDimensional ℝ V] [TopologicalSpace M] in
/-- The end loops of `u`, read in a chart `φ`, have the derivative of `φ ∘ u` in the end
coordinates `(ε s, t)`, up to the reflection `(s, t) ↦ (-s, t)` on the negative plane: their
distances to the derivative `dt ⊗ w` of a stationary cylinder agree. -/
private theorem norm_fderiv_comp_endLoopMap_sub_snd_smulRight (p : PSSPlane) (φ : M → V)
    (s t : ℝ) (w : V) :
    ‖fderiv ℝ (φ ∘ p.endLoopMap u) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w‖ =
      ‖fderiv ℝ (φ ∘ u ∘ realChart p.cylindricalEndLift) (p.endSign * s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w‖ := by
  cases p
  · have heq : φ ∘ positive.endLoopMap u = φ ∘ u ∘ realChart positive.cylindricalEndLift :=
      funext fun ⟨s', t'⟩ ↦ by simp [TauCeti.Complex.realChart_mk]
    rw [heq, endSign_positive, one_mul]
  · have heq : φ ∘ negative.endLoopMap u =
        fun z : ℝ × ℝ ↦ (φ ∘ u ∘ realChart negative.cylindricalEndLift) (-z.1, z.2) :=
      funext fun ⟨s', t'⟩ ↦ by simp [TauCeti.Complex.realChart_mk]
    rw [heq, norm_fderiv_comp_neg_fst_sub_snd_smulRight, endSign_negative, neg_one_mul]

/-- **The end of a Floer PSS plane at a nondegenerate orbit has a smooth `C¹` limit in a chart.**
Under the hypotheses of
`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_pssPlanePerturbation`, with the
Hamiltonian read in the chart `φ` as a smooth Hamiltonian `H'`, there is a smooth `1`-periodic
orbit `ξ` of `H'` in the image of `B`, hence in the target of `φ`, such that the end loops
`ℓ_s(t) = u(φ_e(ε s + i t))` of `u` (`TauCeti.Floer.PSSPlane.endLoopMap`) eventually lie in the
source of `φ` and converge to the stationary cylinder of `ξ` in `C¹`: for every `ε' > 0`,
eventually

`‖φ(ℓ_s(t)) - ξ(t)‖ + ‖d(φ ∘ ℓ)(s, t) - dt ⊗ ξ'(t)‖ ≤ ε'`

for every `t`. These are the end hypotheses of the energy identity of a PSS plane at cap classes,
`integral_floerEnergyDensity_pssPlanePerturbation_eq_endSign_mul_action_add_area`. -/
theorem exists_contDiff_forall_eventually_norm_sub_add_norm_fderiv_sub_le_endLoopMap
    (hω : ω.IsNondegenerate) (p : PSSPlane) (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞))
    {J : ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
    {J' : ℝ → V → AlmostComplexStructure V} {W : Set (ℝ × V)}
    (hφ : ∀ y ∈ B, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    (hHH' : ∀ t, ∀ y ∈ B, H t =ᶠ[𝓝 y] H' t ∘ φ)
    (hH' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H')) (hH'per : Periodic H' 1)
    (hJJ' : ∀ t, ∀ y ∈ B, IsComplexLinearMap (J t y) (J' t (φ y)) (mvfderiv I φ y).toLinearMap)
    (hW : IsOpen W)
    (hJ' : ContDiffOn ℝ 2 (fun q : ℝ × V ↦ (J' q.1 q.2).toLinearMap.toContinuousLinearMap) W)
    (hJ'per : Periodic J' 1) (hB : IsCompact B) (hBφ : B ⊆ φ.source) (hBW : univ ×ˢ (φ '' B) ⊆ W)
    (hJt : ∀ t, ∀ y ∈ B, (hω.symplecticFormAt y).Tames (J t y))
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u {z | r < ‖Complex.equivRealProdCLM.symm z‖})
    (huB : ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ → u z ∈ B)
    (hfloer : ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p.endCoord (Complex.equivRealProdCLM.symm z)).im (u z))
        (ω.perturbedMFDeriv
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap)
    (hE : ∫⁻ z in {z | r < ‖Complex.equivRealProdCLM.symm z‖},
      ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z) ≠ ⊤)
    {L : ℝ≥0} (hL : LipschitzWith L (ω₀.timeDependentHamiltonianSuspension H'))
    (hnd : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' t) (x t)) t) → (∀ t, x t ∈ φ '' B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω₀.timeDependentHamiltonianFlow H' hL 0 1) (x 0)) :
    ∃ ξ : ℝ → V, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ ∧ Periodic ξ 1 ∧
      (∀ t, HasDerivAt ξ (ω₀.hamiltonianVectorField (H' t) (ξ t)) t) ∧ (∀ t, ξ t ∈ φ '' B) ∧
      (∀ t, ξ t ∈ φ.target) ∧ (∀ᶠ s in atTop, ∀ t, p.endLoopMap u (s, t) ∈ φ.source) ∧
      ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖φ (p.endLoopMap u (s, t)) - ξ t‖ +
        ‖fderiv ℝ (φ ∘ p.endLoopMap u) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε := by
  obtain ⟨y, hyper, hy, κ, hκ, C, hdecay⟩ :=
    hω.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_pssPlanePerturbation p φ hφ hHH'
      (hH'.of_le (by simp)) hH'per hJJ' hW hJ' hJ'per hB hBφ hBW hJt hu huB hfloer hE hL hnd
  -- The end loop at the height `s` runs along the circle of radius `exp (2π s)`, which lies in
  -- the region `‖w‖ > r` for large `s`; there the end lies in `B`.
  have hmemB : ∀ᶠ s in atTop, ∀ t, p.endLoopMap u (s, t) ∈ B := by
    filter_upwards [(Real.tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atTop (by positivity : (0 : ℝ) < 2 * π))).eventually_gt_atTop r]
      with s hs t
    rw [endLoopMap_apply]
    refine huB _ ?_
    rw [ContinuousLinearEquiv.symm_apply_apply, norm_cylindricalEndLift]
    simpa [← mul_assoc] using hs
  -- The bound `C exp (-κ s)` tends to `0`.
  have hexp := Real.tendsto_const_mul_exp_neg_mul_atTop C hκ
  have hconv : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖φ (p.endLoopMap u (s, t)) - y t‖ +
      ‖fderiv ℝ (φ ∘ p.endLoopMap u) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv y t)‖ ≤ ε := fun ε hε ↦ by
    filter_upwards [hdecay, (tendsto_order.1 hexp).2 ε hε] with s hs hsε t
    rw [(hy t).deriv, norm_fderiv_comp_endLoopMap_sub_snd_smulRight, endLoopMap_apply]
    exact (hs t).trans hsε.le
  -- The orbit lies in the compact, hence closed, image `φ(B)`, inside the target of `φ`.
  have hclosed : IsClosed (φ '' B) :=
    (hB.image_of_continuousOn (φ.contMDiffOn.continuousOn.mono hBφ)).isClosed
  have hyB : ∀ t, y t ∈ φ '' B := fun t ↦ by
    refine hclosed.mem_of_tendsto (b := atTop) (f := fun s ↦ φ (p.endLoopMap u (s, t))) ?_
      (hmemB.mono fun s hs ↦ mem_image_of_mem φ (hs t))
    refine Metric.tendsto_nhds.2 fun ε hε ↦ (hconv (ε / 2) (half_pos hε)).mono fun s hs ↦ ?_
    rw [dist_eq_norm]
    linarith [hs t, norm_nonneg (fderiv ℝ (φ ∘ p.endLoopMap u) (s, t) -
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv y t))]
  have hyC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) y := by
    simpa using ω₀.contDiff_of_hasDerivAt_hamiltonianVectorField (n := ⊤) (by simpa using hH') hy
  refine ⟨y, hyC, hyper, hy, hyB, fun t ↦ ?_, hmemB.mono fun s hs t ↦ hBφ (hs t), hconv⟩
  obtain ⟨x, hx, hxy⟩ := hyB t
  exact hxy ▸ φ.map_source (hBφ hx)

end End

section CapClass

variable [I.Boundaryless] {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ⊤ M]
  [CompactSpace M] [T2Space M] {ω : SmoothTwoForm I M} {hσ : IsSmoothForm I 1 ω.val}
  {hdσ : mextDeriv ω.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {p : PSSPlane} {H : ℝ → M → ℝ} {y : M} {γ : Path y y} {v : ℝ × ℝ → M} {B : Set M} {r : ℝ}
  {J : ∀ z, AlmostComplexStructure (TangentSpace I (v z))}

omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The end hypotheses of the energy identity of a PSS plane at cap classes, for a Floer plane
whose end is cylindrical and nondegenerate in a symplectic chart: the end loops converge in `C¹`,
through the chart, to a smooth loop in its target. -/
private theorem exists_endHypotheses_of_cylindrical (hω : ω.IsNondegenerate)
    (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) v)
    (hE : Integrable (ω.floerEnergyDensity
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) v))
    (hB : IsCompact B) (hvB : ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ → v z ∈ B)
    {Jq : ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
    (hJq : ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      J z = Jq (p.endCoord (Complex.equivRealProdCLM.symm z)).im (v z))
    (hJt : ∀ t, ∀ y ∈ B, (hω.symplecticFormAt y).Tames (Jq t y))
    (hfloer : ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          v z).toLinearMap)
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) (hBφ : B ⊆ φ.source)
    (hφ : ∀ y ∈ B, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    (hHH' : ∀ t, ∀ y ∈ B, H t =ᶠ[𝓝 y] H' t ∘ φ)
    (hH' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H')) (hH'per : Periodic H' 1)
    {J' : ℝ → V → AlmostComplexStructure V}
    (hJJ' : ∀ t, ∀ y ∈ B, IsComplexLinearMap (Jq t y) (J' t (φ y)) (mvfderiv I φ y).toLinearMap)
    {W : Set (ℝ × V)} (hW : IsOpen W)
    (hJ' : ContDiffOn ℝ 2 (fun q : ℝ × V ↦ (J' q.1 q.2).toLinearMap.toContinuousLinearMap) W)
    (hJ'per : Periodic J' 1) (hBW : univ ×ˢ (φ '' B) ⊆ W)
    {L : ℝ≥0} (hL : LipschitzWith L (ω₀.timeDependentHamiltonianSuspension H'))
    (hnd : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' t) (x t)) t) → (∀ t, x t ∈ φ '' B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω₀.timeDependentHamiltonianFlow H' hL 0 1) (x 0)) :
    ∃ ξ : ℝ → V, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ ∧ Periodic ξ 1 ∧ (∀ t, ξ t ∈ φ.target) ∧
      (∀ᶠ s in atTop, ∀ t, p.endLoopMap v (s, t) ∈ φ.source) ∧
      ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖φ (p.endLoopMap v (s, t)) - ξ t‖ +
        ‖fderiv ℝ (φ ∘ p.endLoopMap v) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε := by
  obtain ⟨ξ, hξ, hξp, -, -, hξφ, hsrc, hconv⟩ :=
    hω.exists_contDiff_forall_eventually_norm_sub_add_norm_fderiv_sub_le_endLoopMap p φ hφ hHH'
      hH' hH'per hJJ' hW hJ' hJ'per hB hBφ hBW hJt (hv.contMDiffOn.of_le (by simp)) hvB
      (fun z hz ↦ hJq z hz ▸ hfloer z hz) (hE.integrableOn.lintegral_lt_top.ne) hL hnd
  exact ⟨ξ, hξ, hξp, hξφ, hsrc, hconv⟩

/-- **The energy identity of a Floer PSS plane with a nondegenerate end at cap classes of its
asymptotic loop.** Let `ω` be a closed nondegenerate two-form on a compact manifold `M`, `a` a
homomorphism on `H₂(M; ℤ)` that agrees with the integral of `ω` on the Hurewicz classes of
spheres, and `H` a period-one `C¹` Hamiltonian. Let `v` be a smooth map of the plane whose end
loops converge to the loop `γ` and whose Floer energy density for the perturbation of the PSS plane
`p` and symplectic area density are integrable. Suppose that `v` solves the Floer equation on a
part `‖w‖ > r` of the end, takes values there in a compact set `B` in the source of a symplectic
chart `φ`, for a structure cylindrical there, and that, read in `φ`, `H` is a smooth Hamiltonian
`H'` whose `1`-periodic orbits in `φ(B)` are nondegenerate, as in
`exists_contDiff_forall_eventually_norm_sub_add_norm_fderiv_sub_le_endLoopMap`. Then for every cap
class `κ` of `γ`

`∫ E = ε (A_H(γ, κ) + a(κ -ᵥ u)) - ∫ R_K(v)`,

where `ε` is the sign of the end of `p`, `A_H(γ, κ)` is the capped action
`TauCeti.Floer.SphericalCapClass.action` and `u` is the cap class of the plane
(`TauCeti.Floer.PSSPlane.capClass`). -/
theorem
    integral_floerEnergyDensity_pssPlanePerturbation_eq_endSign_mul_action_add_area_of_cylindrical
    (hω : ω.IsNondegenerate) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H))
    (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) v)
    (hγ : ∀ t : unitInterval, Tendsto (p.endLoopMap v) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (h : ∃ u, IsSmoothBasedCap I γ u)
    (hE : Integrable (ω.floerEnergyDensity
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) v))
    (hA : Integrable fun z ↦
      ω.val (v z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (0, 1)])
    (hB : IsCompact B) (hvB : ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ → v z ∈ B)
    {Jq : ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
    (hJq : ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      J z = Jq (p.endCoord (Complex.equivRealProdCLM.symm z)).im (v z))
    (hJt : ∀ t, ∀ y ∈ B, (hω.symplecticFormAt y).Tames (Jq t y))
    (hfloer : ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          v z).toLinearMap)
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) (hBφ : B ⊆ φ.source)
    (hφ : ∀ y ∈ B, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    (hHH' : ∀ t, ∀ y ∈ B, H t =ᶠ[𝓝 y] H' t ∘ φ)
    (hH' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H')) (hH'per : Periodic H' 1)
    {J' : ℝ → V → AlmostComplexStructure V}
    (hJJ' : ∀ t, ∀ y ∈ B, IsComplexLinearMap (Jq t y) (J' t (φ y)) (mvfderiv I φ y).toLinearMap)
    {W : Set (ℝ × V)} (hW : IsOpen W)
    (hJ' : ContDiffOn ℝ 2 (fun q : ℝ × V ↦ (J' q.1 q.2).toLinearMap.toContinuousLinearMap) W)
    (hJ'per : Periodic J' 1) (hBW : univ ×ˢ (φ '' B) ⊆ W)
    {L : ℝ≥0} (hL : LipschitzWith L (ω₀.timeDependentHamiltonianSuspension H'))
    (hnd : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' t) (x t)) t) → (∀ t, x t ∈ φ '' B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω₀.timeDependentHamiltonianFlow H' hL 0 1) (x 0))
    (κ : SphericalCapClass a c γ) :
    ∫ z, ω.floerEnergyDensity
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) v z =
      p.endSign * (SphericalCapClass.action hσ hdσ ha H h κ +
        PeriodGroup.area _ _ (κ -ᵥ p.capClass a c hv.continuous hγ)) -
      ∫ z, ω.hamiltonianCurvature
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) z (v z) := by
  obtain ⟨ξ, hξ, hξp, hξφ, hsrc, hconv⟩ :=
    exists_endHypotheses_of_cylindrical hω hv hE hB hvB hJq hJt hfloer φ hBφ hφ hHH' hH' hH'per
      hJJ' hW hJ' hJ'per hBW hL hnd
  exact hω.integral_floerEnergyDensity_pssPlanePerturbation_eq_endSign_mul_action_add_area hH hHs
    hv hγ hξ hξp hξφ hsrc hconv ha h hE hA κ

/-- **The energy cutoff of a Floer PSS plane with a nondegenerate end at cap classes of its
asymptotic loop.** Under the hypotheses of
`integral_floerEnergyDensity_pssPlanePerturbation_eq_endSign_mul_action_add_area_of_cylindrical`,
if `|H| ≤ B'` then the energy of `v` is at most `ε (A_H(γ, κ) + a(κ -ᵥ u)) + B'`, where `u` is the
cap class of the plane: bounding the capped action of the orbit and the area of the class in which
the plane is counted bounds its energy. -/
theorem
  integral_floerEnergyDensity_pssPlanePerturbation_le_endSign_mul_action_add_area_add_of_cylindrical
    (hω : ω.IsNondegenerate) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H))
    (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) v)
    (hγ : ∀ t : unitInterval, Tendsto (p.endLoopMap v) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (h : ∃ u, IsSmoothBasedCap I γ u)
    (hE : Integrable (ω.floerEnergyDensity
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) v))
    (hA : Integrable fun z ↦
      ω.val (v z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (0, 1)])
    (hB : IsCompact B) (hvB : ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ → v z ∈ B)
    {Jq : ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
    (hJq : ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      J z = Jq (p.endCoord (Complex.equivRealProdCLM.symm z)).im (v z))
    (hJt : ∀ t, ∀ y ∈ B, (hω.symplecticFormAt y).Tames (Jq t y))
    (hfloer : ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          v z).toLinearMap)
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) (hBφ : B ⊆ φ.source)
    (hφ : ∀ y ∈ B, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    (hHH' : ∀ t, ∀ y ∈ B, H t =ᶠ[𝓝 y] H' t ∘ φ)
    (hH' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H')) (hH'per : Periodic H' 1)
    {J' : ℝ → V → AlmostComplexStructure V}
    (hJJ' : ∀ t, ∀ y ∈ B, IsComplexLinearMap (Jq t y) (J' t (φ y)) (mvfderiv I φ y).toLinearMap)
    {W : Set (ℝ × V)} (hW : IsOpen W)
    (hJ' : ContDiffOn ℝ 2 (fun q : ℝ × V ↦ (J' q.1 q.2).toLinearMap.toContinuousLinearMap) W)
    (hJ'per : Periodic J' 1) (hBW : univ ×ˢ (φ '' B) ⊆ W)
    {L : ℝ≥0} (hL : LipschitzWith L (ω₀.timeDependentHamiltonianSuspension H'))
    (hnd : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' t) (x t)) t) → (∀ t, x t ∈ φ '' B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω₀.timeDependentHamiltonianFlow H' hL 0 1) (x 0))
    {B' : ℝ} (hB' : ∀ t x, |H t x| ≤ B') (κ : SphericalCapClass a c γ) :
    ∫ z, ω.floerEnergyDensity
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) v z ≤
      p.endSign * (SphericalCapClass.action hσ hdσ ha H h κ +
        PeriodGroup.area _ _ (κ -ᵥ p.capClass a c hv.continuous hγ)) + B' := by
  obtain ⟨ξ, hξ, hξp, hξφ, hsrc, hconv⟩ :=
    exists_endHypotheses_of_cylindrical hω hv hE hB hvB hJq hJt hfloer φ hBφ hφ hHH' hH' hH'per
      hJJ' hW hJ' hJ'per hBW hL hnd
  exact hω.integral_floerEnergyDensity_pssPlanePerturbation_le_endSign_mul_action_add_area_add hH
    hHs hv hγ hξ hξp hξφ hsrc hconv ha h hE hA hB' κ

/-- **The capped action bound of a Floer PSS plane with a nondegenerate end at cap classes of its
asymptotic loop.** Under the hypotheses of
`integral_floerEnergyDensity_pssPlanePerturbation_eq_endSign_mul_action_add_area_of_cylindrical`,
with `|H| ≤ B'`, if `v` solves the Floer equation on the whole plane for almost complex structures
`J(z)` tamed by `ω`, then

`-B' ≤ ε (A_H(γ, κ) + a(κ -ᵥ u))`,

where `u` is the cap class of the plane. On the negative plane, `ε = -1`, this bounds the area
`a(κ -ᵥ u)` of the class in which the plane is counted relative to the reference cap class `κ` by
`B' - A_H(γ, κ)`; on the positive plane it bounds it below by `-B' - A_H(γ, κ)`. -/
theorem neg_le_endSign_mul_action_add_area_pssPlanePerturbation_of_cylindrical
    (hω : ω.IsNondegenerate) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H))
    (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) v)
    (hγ : ∀ t : unitInterval, Tendsto (p.endLoopMap v) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (h : ∃ u, IsSmoothBasedCap I γ u)
    (hE : Integrable (ω.floerEnergyDensity
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) v))
    (hA : Integrable fun z ↦
      ω.val (v z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (0, 1)])
    (hB : IsCompact B) (hvB : ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ → v z ∈ B)
    {Jq : ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
    (hJq : ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      J z = Jq (p.endCoord (Complex.equivRealProdCLM.symm z)).im (v z))
    (hJt : ∀ t, ∀ y ∈ B, (hω.symplecticFormAt y).Tames (Jq t y))
    (hJ : ∀ z, (hω.symplecticFormAt (v z)).Tames (J z))
    (hfloer : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedMFDeriv (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        v z).toLinearMap)
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) (hBφ : B ⊆ φ.source)
    (hφ : ∀ y ∈ B, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    (hHH' : ∀ t, ∀ y ∈ B, H t =ᶠ[𝓝 y] H' t ∘ φ)
    (hH' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H')) (hH'per : Periodic H' 1)
    {J' : ℝ → V → AlmostComplexStructure V}
    (hJJ' : ∀ t, ∀ y ∈ B, IsComplexLinearMap (Jq t y) (J' t (φ y)) (mvfderiv I φ y).toLinearMap)
    {W : Set (ℝ × V)} (hW : IsOpen W)
    (hJ' : ContDiffOn ℝ 2 (fun q : ℝ × V ↦ (J' q.1 q.2).toLinearMap.toContinuousLinearMap) W)
    (hJ'per : Periodic J' 1) (hBW : univ ×ˢ (φ '' B) ⊆ W)
    {L : ℝ≥0} (hL : LipschitzWith L (ω₀.timeDependentHamiltonianSuspension H'))
    (hnd : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' t) (x t)) t) → (∀ t, x t ∈ φ '' B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω₀.timeDependentHamiltonianFlow H' hL 0 1) (x 0))
    {B' : ℝ} (hB' : ∀ t x, |H t x| ≤ B') (κ : SphericalCapClass a c γ) :
    -B' ≤ p.endSign * (SphericalCapClass.action hσ hdσ ha H h κ +
      PeriodGroup.area _ _ (κ -ᵥ p.capClass a c hv.continuous hγ)) := by
  obtain ⟨ξ, hξ, hξp, hξφ, hsrc, hconv⟩ :=
    exists_endHypotheses_of_cylindrical hω hv hE hB hvB hJq hJt (fun z _ ↦ hfloer z) φ hBφ hφ
      hHH' hH' hH'per hJJ' hW hJ' hJ'per hBW hL hnd
  exact hω.neg_le_endSign_mul_action_add_area_pssPlanePerturbation hH hHs hv hγ hξ hξp hξφ hsrc
    hconv ha h hE hA hB' hJ hfloer κ

end CapClass

end TauCeti.SmoothTwoForm.IsNondegenerate

end
