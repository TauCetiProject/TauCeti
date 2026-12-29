/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Action
public import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.LoopLimit
public import TauCeti.Geometry.Symplectic.Floer.Cap.Plane.Basic
public import TauCeti.Geometry.Symplectic.Floer.Plane.Orbit.Energy
import TauCeti.Geometry.Manifold.SmoothSingular.Sphere
import TauCeti.Geometry.Symplectic.Floer.Curvature.CompactSupport
import TauCeti.Geometry.Symplectic.Floer.Manifold.Integral
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Topology.Path.Extend.Basic

/-!
# The energy of a PSS plane at cap classes of its asymptotic loop

Let `v` be a smooth map of the plane into a compact manifold `M`, with end lift
`φ(z) = exp (2π ε z)` of a PSS plane `p` of end sign `ε = ±1`, whose end loops
`t ↦ v(φ(ε s + i t))` converge to a loop `γ` as `s → ∞`, as a finite-energy PSS plane converges to
its asymptotic orbit. The plane sweeps out a disc bounding `γ`, whose cap class `u`
(`TauCeti.Floer.PSSPlane.capClass`) is the cap of `γ` given by the plane. The PSS maps and the unit
of the pair-of-pants product count planes `v` in the class `κ -ᵥ u` of the period group relative to
a reference cap class `κ` of the orbit (`TauCeti.Geometry.Symplectic.Floer.Cap.Unit`). This file
computes the area of `u` and writes the energy identity of a PSS plane in these terms.

* **The area of the cap class of a plane.** If the end loops converge in `C¹`
  (`TauCeti.Floer.HasLoopLimit`), `σ` is a closed `C¹` two-form and `ω` a homomorphism on
  `H₂(M; ℤ)` agreeing with the integral of `σ` on spheres, then the integrals of `v^* σ` over the
  discs `D_R = {‖w‖ ≤ exp (2πR)}` converge to `-ε` times the area of `u`
  (`TauCeti.Floer.PSSPlane.tendsto_setIntegral_closedBall_area_capClass`), so that, if `v^* σ` is
  integrable, `area u = -ε ∫ v^* σ`
  (`TauCeti.Floer.PSSPlane.area_capClass_eq_neg_endSign_mul_integral`). The cap classes of
  `TauCeti.Floer.SphericalCapClass` are oriented from the loop to the centre, so with discs
  oriented from their centre this is `ε ∫ v^* σ`, the area of the plane oriented as its end.
* **The energy identity at cap classes.** For the perturbation `K` of the plane built from a
  Hamiltonian `H`, and every cap class `κ` of `γ`,

  `∫ E = ε (A_H(γ, κ) + ω(κ -ᵥ u)) - ∫ R_K(v)`

  (`integral_floerEnergyDensity_pssPlanePerturbation_eq_endSign_mul_action_add_area` in
  `TauCeti.SmoothTwoForm.IsNondegenerate`), where `A_H(γ, κ)` is the capped action
  `TauCeti.Floer.SphericalCapClass.action`. For `κ = u` the area term vanishes, leaving
  `ε A_H(γ, u) - ∫ R_K(v)`. The same holds for every `C¹` perturbation which agrees with `K` off a
  compact set (`integral_floerEnergyDensity_eq_endSign_mul_action_add_area_of_eqOn`, in the same
  namespace), such as those used to achieve transversality: by Stokes' theorem the energy plus the
  integrated curvature is the same for both.
* **Energy cutoff and action bound.** With `|H| ≤ B` the integrated curvature is at most `B` in
  absolute value, so the energy is at most `ε (A_H(γ, κ) + ω(κ -ᵥ u)) + B`
  (`integral_floerEnergyDensity_pssPlanePerturbation_le_endSign_mul_action_add_area_add`), and for
  a solution of the Floer equation with tamed almost complex structures, whose energy is
  nonnegative, `-B ≤ ε (A_H(γ, κ) + ω(κ -ᵥ u))`
  (`neg_le_endSign_mul_action_add_area_pssPlanePerturbation`). So the areas of the classes in
  which the Floer planes into a capped orbit are counted are bounded above on the negative plane
  and below on the positive plane, and bounding them in the other direction bounds the energy.

**The proof.** The cap class of a plane does not change along a continuous family of planes with
the same end loops (`TauCeti.Floer.PSSPlane.capClass_eq_of_continuous`). Along the radial maps
`z ↦ (1 - μ + μ β(|z|² - 1)) z`, with `β` the smooth transition, the plane is deformed into one
which is constant on the unit disc and agrees with `v` outside the disc of radius `√2`. The end
loops of the deformed plane are constant below the height `0`, so they trace the free homotopy of
loops of the half-cylinder `[0, ∞) × [0, 1]`, along which lifting the trivial cap of the constant
loop subtracts the integral of `σ` over the half-cylinder from its area
(`TauCeti.Floer.RawCap.tendsto_rectangleIntegral_area_sub_area_transportAlong`). Up to the height
`T ≥ 1` the end loops of the deformed plane are a radial reparametrization of the end disc of `v`
at `T`, so their integral is `ε ∫_{D_T} v^* σ` (`TauCeti.rectangleIntegral_comp_endDisc`). The
energy identity is the one for planes whose areas over the discs `D_R` converge
(`integral_floerEnergyDensity_pssPlanePerturbation_of_tendsto`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`).

## Main results

* `TauCeti.Floer.PSSPlane.tendsto_setIntegral_closedBall_area_capClass`,
  `TauCeti.Floer.PSSPlane.area_capClass_eq_neg_endSign_mul_integral`: the area of the cap class of
  a plane.
* `TauCeti.Floer.PSSPlane.abs_area_rawCap_le`: a bound on the integrals over large discs bounds the
  area of the raw cap of a plane.
* `integral_floerEnergyDensity_pssPlanePerturbation_eq_endSign_mul_action_add_area` in
  `TauCeti.SmoothTwoForm.IsNondegenerate`: the energy identity of a PSS plane at cap classes of its
  asymptotic loop.
* `integral_floerEnergyDensity_eq_endSign_mul_action_add_area_of_eqOn` in
  `TauCeti.SmoothTwoForm.IsNondegenerate`: the same for a perturbation changed over a compact set.
* `integral_floerEnergyDensity_pssPlanePerturbation_le_endSign_mul_action_add_area_add` and
  `neg_le_endSign_mul_action_add_area_pssPlanePerturbation` in
  `TauCeti.SmoothTwoForm.IsNondegenerate`: the energy cutoff and the capped action bound.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  planes of the PSS maps, their classes and their energy.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS Colloquium
  Publications 52, 2012, Section 12.1, on the PSS isomorphism and capped orbits.
-/

public section

noncomputable section

open Set Real Function MeasureTheory Filter CategoryTheory AlgebraicTopology HomotopyGroup
open scoped Topology _root_.Manifold

namespace TauCeti.Floer.PSSPlane

/-! ### Squashing the unit disc to the pole -/

/-- The radial factor `1 - μ + μ β(|z|² - 1)` of `TauCeti.Floer.PSSPlane.squash`, with `β` the
smooth transition: it is `1` where `|z|² ≥ 2`, and `1 - μ` where `|z| ≤ 1`. -/
private def squashFactor (μ : ℝ) (z : ℝ × ℝ) : ℝ :=
  1 - μ + μ * smoothTransition (z.1 ^ 2 + z.2 ^ 2 - 1)

/-- The radial map `z ↦ (1 - μ + μ β(|z|² - 1)) z` of the plane: the identity for `μ = 0` and
outside the disc of radius `√2`, and for `μ = 1` the map which squashes the unit disc to the
pole. -/
private def squash (μ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  squashFactor μ z • z

private theorem squash_zero (z : ℝ × ℝ) : squash 0 z = z := by
  simp [squash, squashFactor]

private theorem continuous_squash : Continuous fun q : ℝ × ℝ × ℝ ↦ squash q.1 q.2 := by
  unfold squash squashFactor
  have := smoothTransition.continuous
  fun_prop

private theorem contDiff_squash (μ : ℝ) {n : ℕ∞} : ContDiff ℝ n (squash μ) := by
  unfold squash squashFactor
  have := smoothTransition.contDiff (n := n)
  fun_prop

/-- The point `φ(ε s + i t)` of the end lift at height `s` and angle `t`, in the real coordinates
of the plane, has squared norm `exp (4π s)`. -/
private theorem fst_sq_add_snd_sq_endPoint (p : PSSPlane) (s t : ℝ) :
    (Complex.equivRealProdCLM (p.cylindricalEndLift (↑(p.endSign * s) + ↑t * Complex.I))).1 ^ 2 +
      (Complex.equivRealProdCLM
        (p.cylindricalEndLift (↑(p.endSign * s) + ↑t * Complex.I))).2 ^ 2 =
      Real.exp (4 * π * s) := by
  have hsq (w : ℂ) : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [Complex.equivRealProdCLM_apply, hsq, cylindricalEndLift_eq_circleMap, norm_circleMap_zero,
    abs_of_pos (Real.exp_pos _), ← Real.exp_natCast_mul]
  ring_nf

/-- Beyond the height `1` of the end, the squashing maps are the identity. -/
private theorem squash_endPoint_of_one_le (p : PSSPlane) (μ : ℝ) {s : ℝ} (hs : 1 ≤ s) (t : ℝ) :
    squash μ (Complex.equivRealProdCLM
        (p.cylindricalEndLift (↑(p.endSign * s) + ↑t * Complex.I))) =
      Complex.equivRealProdCLM (p.cylindricalEndLift (↑(p.endSign * s) + ↑t * Complex.I)) := by
  have h2 : 2 ≤ Real.exp (4 * π * s) :=
    (show (2 : ℝ) ≤ 4 * π * s + 1 by nlinarith [Real.two_le_pi]).trans (Real.add_one_le_exp _)
  rw [squash, squashFactor, fst_sq_add_snd_sq_endPoint,
    smoothTransition.one_of_one_le (by linarith)]
  simp

/-- The squashing map `squash 1` sends the end circles below the height `0` to the pole, and reads
along each end circle as the end disc at a height `T`, through the radial reparametrization
`s ↦ β(exp (4π s) - 1) exp (2π (s - T))`. -/
private theorem squash_one_endPoint (p : PSSPlane) (T s t : ℝ) :
    squash 1 (Complex.equivRealProdCLM
        (p.cylindricalEndLift (↑(p.endSign * s) + ↑t * Complex.I))) =
      p.endDisc T
        (smoothTransition (Real.exp (4 * π * s) - 1) * Real.exp (2 * π * (s - T)), t) := by
  rw [squash, squashFactor, fst_sq_add_snd_sq_endPoint, endDisc_def,
    cylindricalEndLift_eq_circleMap, cylindricalEndLift_eq_circleMap, circleMap_zero,
    circleMap_zero, ← map_smul, Complex.real_smul]
  congr 1
  rw [show 2 * π * s = 2 * π * (s - T) + 2 * π * T by ring, Real.exp_add]
  push_cast
  ring

/-! ### The cap class of the squashed plane -/

section Deformation

variable {X : Type} [TopologicalSpace X] {y : X} {γ : Path y y} {v : ℝ × ℝ → X}
  (ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℝ)
  (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℤ)

omit [TopologicalSpace X] in
/-- Beyond the height `1`, the end loops of a squashed plane are those of the plane. -/
private theorem endLoopMap_comp_squash_of_one_le (p : PSSPlane) (v : ℝ × ℝ → X) (μ : ℝ)
    {z : ℝ × ℝ} (hz : 1 ≤ z.1) : p.endLoopMap (v ∘ squash μ) z = p.endLoopMap v z := by
  rw [endLoopMap_apply, endLoopMap_apply, comp_apply, squash_endPoint_of_one_le p μ hz]

omit [TopologicalSpace X] in
/-- Below the height `0`, the end loops of the plane squashed by `squash 1` are constant at the
image of the pole. -/
private theorem endLoopMap_comp_squash_one_of_nonpos (p : PSSPlane) (v : ℝ × ℝ → X) {z : ℝ × ℝ}
    (hz : z.1 ≤ 0) : p.endLoopMap (v ∘ squash 1) z = v 0 := by
  have h1 : Real.exp (4 * π * z.1) - 1 ≤ 0 := by
    rw [sub_nonpos, Real.exp_le_one_iff]
    nlinarith [Real.pi_pos]
  rw [endLoopMap_apply, comp_apply, squash_one_endPoint p 0, smoothTransition.zero_of_nonpos h1,
    zero_mul, endDisc_mk_zero]

/-- The end loops of the squashed planes converge to the same loops as those of the plane. -/
private theorem tendsto_endLoopMap_comp_squash (p : PSSPlane)
    (hγ : ∀ t : unitInterval, Tendsto (p.endLoopMap v) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (μ : ℝ) (t : unitInterval) :
    Tendsto (p.endLoopMap (v ∘ squash μ)) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)) :=
  (hγ t).congr' ((tendsto_fst.eventually (eventually_ge_atTop 1)).mono
    fun _ hz ↦ (endLoopMap_comp_squash_of_one_le p v μ hz).symm)

/-- **Squashing the unit disc to the pole does not change the cap class of a plane**: the planes
`v ∘ squash μ`, `μ ∈ [0, 1]`, form a continuous family with the end loops of `v` beyond the
height `1`. -/
private theorem capClass_comp_squash (p : PSSPlane) (hv : Continuous v)
    (hγ : ∀ t : unitInterval, Tendsto (p.endLoopMap v) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) :
    p.capClass ω c hv hγ =
      p.capClass ω c (hv.comp (contDiff_squash 1 (n := 0)).continuous)
        (tendsto_endLoopMap_comp_squash p hγ 1) := by
  have hu : Continuous fun q : unitInterval × ℝ × ℝ ↦ (v ∘ squash q.1) q.2 :=
    hv.comp (continuous_squash.comp
      ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd))
  have hγu (μ : unitInterval) (t : unitInterval) :
      Tendsto (fun q : unitInterval × ℝ × ℝ ↦ p.endLoopMap (v ∘ squash q.1) q.2)
        (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ t)) :=
    ((hγ t).comp tendsto_snd).congr' ((tendsto_snd.eventually (tendsto_fst.eventually
      (eventually_ge_atTop 1))).mono fun q hq ↦ (endLoopMap_comp_squash_of_one_le p v q.1 hq).symm)
  convert p.capClass_eq_of_continuous ω c (u := fun μ : unitInterval ↦ v ∘ squash μ) hu hγu
    (hv.comp (contDiff_squash 0 (n := 0)).continuous) (tendsto_endLoopMap_comp_squash p hγ 0)
    (hv.comp (contDiff_squash 1 (n := 0)).continuous) (tendsto_endLoopMap_comp_squash p hγ 1)
    using 2
  exact funext fun z ↦ by simp [squash_zero]

end Deformation

/-! ### The area of the cap class of a plane -/

section Area

-- `ω` names the area homomorphism here, so the `ContDiff` scope, whose notation includes `ω`, is
-- not opened, and smoothness `∞` is written out.
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E] [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M]
  {σ : RoughForm I M ℝ 2} {hσ : IsSmoothForm I 1 σ} {hdσ : mextDeriv σ = 0}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {y : M} {γ : Path y y} {v : ℝ × ℝ → M} {g : ℝ → M}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- Up to the height `T ≥ 1`, the end loops of the plane squashed by `squash 1` sweep out the disc
`D_T` of the plane, through a radial reparametrization of its end disc: their integral of `σ` over
`[0, T] × [0, 1]` is `ε ∫_{D_T} v^* σ`. -/
private theorem rectangleIntegral_endLoopMap_comp_squash_one (p : PSSPlane)
    (hσ : IsSmoothForm I 0 σ) (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v) {T : ℝ} (hT : 1 ≤ T) :
    rectangleIntegral σ (p.endLoopMap (v ∘ squash 1)) (0, 0) (T, 1) =
      p.endSign * ∫ z in Complex.equivRealProdCLM.symm ⁻¹'
          Metric.closedBall 0 (Real.exp (2 * π * T)),
        σ (v z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (0, 1)] := by
  set ρ : ℝ → ℝ := fun s ↦
    smoothTransition (Real.exp (4 * π * s) - 1) * Real.exp (2 * π * (s - T)) with hρ_def
  have hρ : ContDiff ℝ 1 ρ := by
    have := smoothTransition.contDiff (n := 1)
    fun_prop
  have heq : p.endLoopMap (v ∘ squash 1) = (v ∘ p.endDisc T) ∘ Prod.map ρ id :=
    funext fun z ↦ by rw [endLoopMap_apply, comp_apply, squash_one_endPoint p T]; rfl
  have hρ0 : ρ 0 = 0 := by
    simp [hρ_def, smoothTransition.zero_of_nonpos]
  have hρT : ρ T = 1 := by
    have h2 : 2 ≤ Real.exp (4 * π * T) :=
      (show (2 : ℝ) ≤ 4 * π * T + 1 by nlinarith [Real.two_le_pi]).trans (Real.add_one_le_exp _)
    simp only [hρ_def, sub_self, mul_zero, Real.exp_zero, mul_one]
    exact smoothTransition.one_of_one_le (by linarith)
  rw [heq, rectangleIntegral_comp_prodMap_of_contDiff hσ
    (hv.comp (p.contDiff_endDisc T).contMDiff) hρ, hρ0, hρT,
    rectangleIntegral_comp_endDisc hσ isOpen_univ hv.contMDiffOn T (subset_univ _), smul_eq_mul]

/-- **The area of the cap class of a plane is the limit of its areas over discs.** Let `v` be a
smooth map of the plane into a compact manifold whose end loops `t ↦ v(φ(ε s + i t))` converge to
the loop `γ` as `s → ∞`, jointly in the angle, and in `C¹` to a smooth loop
(`TauCeti.Floer.HasLoopLimit`), which need not lie in a chart. Let `σ` be a closed `C¹` two-form and
`ω` a homomorphism on `H₂(M; ℤ)` that agrees with the integral of `σ` on the Hurewicz classes of
spheres. If `γ` has a smooth based cap, then the integrals of `v^* σ` over the discs
`D_R = {‖w‖ ≤ exp (2πR)}` converge, as `R → ∞`, to `-ε` times the area of the cap class of the
plane. -/
theorem tendsto_setIntegral_closedBall_area_capClass (p : PSSPlane)
    (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) v)
    (hγ : ∀ t : unitInterval, Tendsto (p.endLoopMap v) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hL : HasLoopLimit I (p.endLoopMap v) g)
    (hω : ∀ a, ω (hurewiczIntHom M y 1 a) = sphereIntegralHom y hσ hdσ a)
    (h : ∃ u, IsSmoothBasedCap I γ u) :
    Tendsto (fun R ↦ ∫ z in Complex.equivRealProdCLM.symm ⁻¹'
        Metric.closedBall 0 (Real.exp (2 * π * R)),
        σ (v z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (0, 1)]) atTop
      (𝓝 (-(p.endSign *
        SphericalCapClass.area hσ hdσ hω h (p.capClass ω c hv.continuous hγ)))) := by
  -- Squash the unit disc to the pole: the cap class does not change, the end loops do not change
  -- beyond the height `1`, and below the height `0` they are constant.
  have hv₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) (v ∘ squash 1) :=
    hv.comp (contDiff_squash 1).contMDiff
  have hγ₁ := tendsto_endLoopMap_comp_squash p hγ 1
  have hF (r t : unitInterval) (hr : (r : ℝ) ∈ Ioo 0 1) :
      p.endLoopHomotopy hv₁.continuous hγ₁ (r, t) =
        p.endLoopMap (v ∘ squash 1) (max (Real.log (r / (1 - r))) 0, t) := by
    rw [endLoopHomotopy_apply_of_mem_Ioo _ _ _ hr]
    refine (p.endLoopMap_apply (v ∘ squash 1) (Real.log (r / (1 - r)), t)).symm.trans ?_
    rcases le_total (Real.log (r / (1 - r))) 0 with hl | hl
    · rw [max_eq_right hl,
        endLoopMap_comp_squash_one_of_nonpos p v (z := (Real.log (r / (1 - r)), t)) hl,
        endLoopMap_comp_squash_one_of_nonpos p v (z := (0, t)) le_rfl]
    · rw [max_eq_left hl]
  -- The area of a cap lifted along a convergent end, for the trivial cap of the constant loop.
  have key := RawCap.tendsto_rectangleIntegral_area_sub_area_transportAlong hσ hdσ
    (p.contMDiff_endLoopMap hv₁) (fun z ↦ p.periodic_endLoopMap (v ∘ squash 1) z.1 z.2)
    (hL.congr fun s t hs ↦ endLoopMap_comp_squash_of_one_le p v 1 (z := (s, t)) hs.le)
    (p.endLoopHomotopy hv₁.continuous hγ₁) hF ⟨_, isSmoothBasedCap_refl _⟩ h (𝟙 _)
  rw [RawCap.area_id hσ hdσ, zero_sub, ← rawCap_def] at key
  rw [capClass_comp_squash, capClass_def, SphericalCapClass.area_mk, ← mul_neg]
  refine (key.const_mul p.endSign).congr' ((eventually_ge_atTop 1).mono fun T hT ↦ ?_)
  rw [rectangleIntegral_endLoopMap_comp_squash_one p (hσ.of_le (by simp)) (hv.of_le (by simp)) hT,
    ← mul_assoc, endSign_mul_endSign, one_mul]

/-- **The area of the cap class of a plane.** Under the hypotheses of
`TauCeti.Floer.PSSPlane.tendsto_setIntegral_closedBall_area_capClass`, if the pullback `v^* σ` is
integrable over the plane, then the cap class of the plane has area `-ε ∫ v^* σ`. With discs
oriented from their centre, as in the capped action, this is `ε ∫ v^* σ`, the integral of `σ`
over the plane oriented as its end. -/
theorem area_capClass_eq_neg_endSign_mul_integral (p : PSSPlane)
    (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) v)
    (hγ : ∀ t : unitInterval, Tendsto (p.endLoopMap v) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hL : HasLoopLimit I (p.endLoopMap v) g)
    (hω : ∀ a, ω (hurewiczIntHom M y 1 a) = sphereIntegralHom y hσ hdσ a)
    (h : ∃ u, IsSmoothBasedCap I γ u)
    (hA : Integrable fun z ↦
      σ (v z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (0, 1)]) :
    SphericalCapClass.area hσ hdσ hω h (p.capClass ω c hv.continuous hγ) =
      -(p.endSign * ∫ z,
        σ (v z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (0, 1)]) := by
  -- The discs `D_R` exhaust the plane, so the integrals over them converge to the integral.
  have hcover := (aecover_preimage_closedBall (μ := volume) (x₀ := (0 : ℂ))
    Complex.equivRealProdCLM.symm.continuous (Real.tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atTop Real.two_pi_pos))).integral_tendsto_of_countably_generated hA
  rw [tendsto_nhds_unique hcover (p.tendsto_setIntegral_closedBall_area_capClass hv hγ hL hω h),
    mul_neg, ← mul_assoc, endSign_mul_endSign, one_mul, neg_neg]

/-- **Bounded integrals bound the area of the cap of a plane.** Let `v` be a smooth plane whose end
loops converge to `γ`, as in
`TauCeti.Floer.PSSPlane.tendsto_setIntegral_closedBall_area_capClass`, and `σ` a closed `C¹`
two-form. If the integrals of `v^* σ` over the discs `D_R = {‖w‖ ≤ exp (2πR)}` are at most `C` in
absolute value for large `R`, then so is the `σ`-area of the raw cap of the plane. -/
theorem abs_area_rawCap_le (p : PSSPlane) (hσ : IsSmoothForm I 1 σ) (hdσ : mextDeriv σ = 0)
    (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) v)
    (hγ : ∀ t : unitInterval, Tendsto (p.endLoopMap v) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hL : HasLoopLimit I (p.endLoopMap v) g)
    (h : ∃ u, IsSmoothBasedCap I γ u) {C : ℝ}
    (hC : ∀ᶠ R in atTop, ‖∫ z in Complex.equivRealProdCLM.symm ⁻¹'
        Metric.closedBall 0 (Real.exp (2 * π * R)),
      σ (v z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (0, 1)]‖ ≤ C) :
    |RawCap.area σ h (p.rawCap hv.continuous hγ)| ≤ C := by
  -- The integral of `σ` over spheres is a homomorphism on `H₂(M; ℤ)`.
  obtain ⟨P, hP⟩ := exists_addMonoidHom_hurewiczIntHom_eq_sphereIntegralHom hσ hdσ
  have hlim := p.tendsto_setIntegral_closedBall_area_capClass (c := 0) hv hγ hL (hP y) h
  rw [capClass_def, SphericalCapClass.area_mk] at hlim
  have hle := le_of_tendsto hlim.norm hC
  rwa [norm_neg, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_endSign, one_mul] at hle

end Area

end TauCeti.Floer.PSSPlane

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer Floer.PSSPlane

-- `ω` names the symplectic form here and `a` the area homomorphism, so the `ContDiff` scope, whose
-- notation includes `ω`, is not opened, and smoothness `∞` is written out.
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [FiniteDimensional ℝ E] [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [T2Space M] {ω : SmoothTwoForm I M} {hσ : IsSmoothForm I 1 ω.val} {hdσ : mextDeriv ω.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {p : PSSPlane} {H : ℝ → M → ℝ} {y : M} {γ : Path y y} {v : ℝ × ℝ → M} {g : ℝ → M}

/-- **The energy identity of a PSS plane at cap classes of its asymptotic loop.** Let `ω` be a
closed nondegenerate two-form on a compact manifold `M`, `a` a homomorphism on `H₂(M; ℤ)` that
agrees with the integral of `ω` on the Hurewicz classes of spheres, and `H` a period-one `C¹`
Hamiltonian. Let `v` be a smooth map of the plane whose end loops converge to the loop `γ`, as in
`TauCeti.Floer.PSSPlane.area_capClass_eq_neg_endSign_mul_integral`, and whose Floer energy density
for the perturbation of the PSS plane `p` is integrable. The area density `v^* ω` need not be
integrable. Then for every cap class `κ` of `γ`

`∫ E = ε (A_H(γ, κ) + a(κ -ᵥ u)) - ∫ R_K(v)`,

where `ε` is the sign of the end of `p`, `A_H(γ, κ)` is the capped action
`TauCeti.Floer.SphericalCapClass.action`, `u` is the cap class of the plane
(`TauCeti.Floer.PSSPlane.capClass`) and `a(κ -ᵥ u)` is the area of the class of the period group by
which `κ` differs from it, the class in which the plane is counted relative to the reference cap
class `κ`. For `κ = u` the area term vanishes and the energy is `ε` times the capped action of `γ`
capped by the plane, minus `∫ R_K(v)`. -/
theorem integral_floerEnergyDensity_pssPlanePerturbation_eq_endSign_mul_action_add_area
    (hω : ω.IsNondegenerate) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H))
    (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) v)
    (hγ : ∀ t : unitInterval, Tendsto (p.endLoopMap v) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hL : HasLoopLimit I (p.endLoopMap v) g)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (h : ∃ u, IsSmoothBasedCap I γ u)
    (hE : Integrable (ω.floerEnergyDensity
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) v))
    (κ : SphericalCapClass a c γ) :
    ∫ z, ω.floerEnergyDensity
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) v z =
      p.endSign * (SphericalCapClass.action hσ hdσ ha H h κ +
        PeriodGroup.area _ _ (κ -ᵥ p.capClass a c hv.continuous hγ)) -
      ∫ z, ω.hamiltonianCurvature
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) z (v z) := by
  -- The end loops at the heights `R` converge to the periodic extension of `γ`, so their
  -- Hamiltonian terms converge by dominated convergence, `H` being bounded on `[0, 1] × M`.
  have hx (t : ℝ) : Tendsto (fun R ↦ v (Complex.equivRealProdCLM
      (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I)))) atTop
      (𝓝 (γ.extend (Int.fract t))) := by
    simpa only [endLoopMap_apply, id] using
      γ.tendsto_apply_extend_fract (fun s ↦ p.periodic_endLoopMap v s) hγ tendsto_id t
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (hHs.continuous.continuousOn (s := Icc (0 : ℝ) 1 ×ˢ (univ : Set M)))
  -- The areas of the discs `D_R` converge to `-ε` times the area of the cap class of the plane.
  have harea := p.tendsto_setIntegral_closedBall_area_capClass (c := c) hv hγ hL ha h
  simp only [← eval₂_mfderiv_stdComplexLine ω] at harea
  rw [hω.integral_floerEnergyDensity_pssPlanePerturbation_of_tendsto hH hHs (hv.of_le (by simp))
      tendsto_id hx (.of_forall fun R t ht ↦ hB (t, _) ⟨ht, mem_univ _⟩) hE harea,
    SphericalCapClass.action_eq_neg_area_add, ← SphericalCapClass.area_sub_area ha h,
    γ.intervalIntegral_extend_fract]
  ring

/-- **The energy identity at cap classes for a perturbation changed over a compact set.** Let `ω`,
`a`, `H`, `v` and `γ` be as in
`integral_floerEnergyDensity_pssPlanePerturbation_eq_endSign_mul_action_add_area`, and let
`K = K_s ds + K_t dt` be a `C¹` perturbation on the plane which agrees, off a compact set `D`, with
the perturbation of the PSS plane `p` given by `H`. If the energy density of `v` for `K` is
integrable, then for every cap class `κ` of `γ`

`∫ E_K(v) = ε (A_H(γ, κ) + a(κ -ᵥ u)) - ∫ R_K(v)`,

where `ε` is the sign of the end of `p` and `u` is the cap class of the plane. The topological
energy does not see the change of the perturbation, by Stokes' theorem. -/
theorem integral_floerEnergyDensity_eq_endSign_mul_action_add_area_of_eqOn
    (hω : ω.IsNondegenerate) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H)) {Ks Kt : ℝ × ℝ → M → ℝ}
    (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Kt)) {D : Set (ℝ × ℝ)}
    (hD : IsCompact D)
    (hs : EqOn Ks (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1) Dᶜ)
    (ht : EqOn Kt (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) Dᶜ)
    (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) v)
    (hγ : ∀ t : unitInterval, Tendsto (p.endLoopMap v) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hL : HasLoopLimit I (p.endLoopMap v) g)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (h : ∃ u, IsSmoothBasedCap I γ u) (hE : Integrable (ω.floerEnergyDensity Ks Kt v))
    (κ : SphericalCapClass a c γ) :
    ∫ z, ω.floerEnergyDensity Ks Kt v z =
      p.endSign * (SphericalCapClass.action hσ hdσ ha H h κ +
        PeriodGroup.area _ _ (κ -ᵥ p.capClass a c hv.continuous hγ)) -
      ∫ z, ω.hamiltonianCurvature Ks Kt z (v z) := by
  have hv₁ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v univ := (hv.of_le (by simp)).contMDiffOn
  have hP (w : ℂ) := (p.contMDiff_uncurry_perturbation (n := 1) hH hHs w).contMDiffOn
    (s := univ ×ˢ univ)
  -- The curvature of `K` is continuous on `D`, and off `D` it is the one for `H`.
  have hRP := ω.integrable_hamiltonianCurvature_pssPlanePerturbation (p := p) hH hHs hv.continuous
  have hRK : Integrable fun z ↦ ω.hamiltonianCurvature Ks Kt z (v z) := by
    rw [← integrableOn_univ, ← union_compl_self D]
    refine .union (((hω.continuousOn_hamiltonianCurvature_comp isOpen_univ
      (fun z _ x ↦ hKs (z, x)) (fun z _ x ↦ hKt (z, x)) hv.continuous.continuousOn).mono
        (subset_univ _)).integrableOn_compact hD)
      (hRP.integrableOn.congr_fun (fun z hz ↦ ?_) hD.measurableSet.compl)
    have hDz := hD.isClosed.isOpen_compl.mem_nhds hz
    exact congrFun (ω.hamiltonianCurvature_congr_of_eventuallyEq (eventually_of_mem hDz hs)
      (eventually_of_mem hDz ht)).symm (v z)
  -- So the energy plus the integrated curvature is the same for `K` as for `H`.
  linarith [hω.integral_floerEnergyDensity_add_hamiltonianCurvature_eq_of_eqOn isOpen_univ hv₁
      hKs.contMDiffOn hKt.contMDiffOn (hP 1) (hP Complex.I) hD (subset_univ D) hs ht hE hRK hRP,
    hω.integral_floerEnergyDensity_pssPlanePerturbation_eq_endSign_mul_action_add_area hH hHs hv
      hγ hL ha h (hω.integrable_floerEnergyDensity_of_eqOn isOpen_univ hv₁ (hP 1) (hP Complex.I) hD
        (subset_univ D) hs ht hE hRP.integrableOn) κ]

/-- **The energy cutoff of a PSS plane at cap classes of its asymptotic loop.** Under the
hypotheses of `integral_floerEnergyDensity_pssPlanePerturbation_eq_endSign_mul_action_add_area`,
if `|H| ≤ B` then the energy of `v` is at most `ε (A_H(γ, κ) + a(κ -ᵥ u)) + B`, where `u` is the
cap class of the plane: bounding the capped action of `γ` and the area of the class in which the
plane is counted bounds its energy. -/
theorem integral_floerEnergyDensity_pssPlanePerturbation_le_endSign_mul_action_add_area_add
    (hω : ω.IsNondegenerate) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H))
    (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) v)
    (hγ : ∀ t : unitInterval, Tendsto (p.endLoopMap v) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hL : HasLoopLimit I (p.endLoopMap v) g)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (h : ∃ u, IsSmoothBasedCap I γ u)
    (hE : Integrable (ω.floerEnergyDensity
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) v))
    {B : ℝ} (hB : ∀ t x, |H t x| ≤ B) (κ : SphericalCapClass a c γ) :
    ∫ z, ω.floerEnergyDensity
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) v z ≤
      p.endSign * (SphericalCapClass.action hσ hdσ ha H h κ +
        PeriodGroup.area _ _ (κ -ᵥ p.capClass a c hv.continuous hγ)) + B := by
  rw [hω.integral_floerEnergyDensity_pssPlanePerturbation_eq_endSign_mul_action_add_area hH hHs hv
    hγ hL ha h hE κ]
  linarith [(abs_le.1 (ω.abs_integral_hamiltonianCurvature_pssPlanePerturbation_le
    (p := p) hH hHs hB v)).1]

/-- **The capped action bound of a Floer PSS plane at cap classes of its asymptotic loop.** Under
the hypotheses of
`integral_floerEnergyDensity_pssPlanePerturbation_eq_endSign_mul_action_add_area`, with `|H| ≤ B`,
if `v` solves the Floer equation `(dv - X_K)^{0,1} = 0` on the plane for almost complex structures
`J(z)` tamed by `ω`, then its energy is nonnegative and

`-B ≤ ε (A_H(γ, κ) + a(κ -ᵥ u))`,

where `u` is the cap class of the plane. On the negative plane, `ε = -1`, this bounds the area
`a(κ -ᵥ u)` of the class in which the plane is counted relative to the reference cap class `κ` by
`B - A_H(γ, κ)`; on the positive plane it bounds it below by `-B - A_H(γ, κ)`. -/
theorem neg_le_endSign_mul_action_add_area_pssPlanePerturbation
    (hω : ω.IsNondegenerate) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H))
    (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) v)
    (hγ : ∀ t : unitInterval, Tendsto (p.endLoopMap v) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hL : HasLoopLimit I (p.endLoopMap v) g)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (h : ∃ u, IsSmoothBasedCap I γ u)
    (hE : Integrable (ω.floerEnergyDensity
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) v))
    {B : ℝ} (hB : ∀ t x, |H t x| ≤ B) {J : ∀ z, AlmostComplexStructure (TangentSpace I (v z))}
    (hJ : ∀ z, (hω.symplecticFormAt (v z)).Tames (J z))
    (hfloer : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedMFDeriv (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        v z).toLinearMap)
    (κ : SphericalCapClass a c γ) :
    -B ≤ p.endSign * (SphericalCapClass.action hσ hdσ ha H h κ +
      PeriodGroup.area _ _ (κ -ᵥ p.capClass a c hv.continuous hγ)) := by
  have hE₀ : 0 ≤ ∫ z, ω.floerEnergyDensity
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) v z :=
    integral_nonneg fun z ↦ floerEnergyDensity_nonneg hω (hJ z) (hfloer z)
  rw [hω.integral_floerEnergyDensity_pssPlanePerturbation_eq_endSign_mul_action_add_area hH hHs hv
    hγ hL ha h hE κ] at hE₀
  linarith [(abs_le.1 (ω.abs_integral_hamiltonianCurvature_pssPlanePerturbation_le
    (p := p) hH hHs hB v)).1]

end TauCeti.SmoothTwoForm.IsNondegenerate
