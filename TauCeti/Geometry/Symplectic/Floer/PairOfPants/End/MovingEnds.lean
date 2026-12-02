/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Chart
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Affine
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Manifold
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Closed
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit

/-!
# Asymptotic orbits at the ends of spheres with moving input ends

A sphere with moving input ends has input ends with centres `c` and nonzero scales `a`, read
through their end lifts `z ↦ c + a φ₀(z)`, and an output end at `∞`, read through `φ_∞`. This file
proves that a finite-energy Floer solution defined along one of these ends, in a closed manifold
`M`, breaks off a `1`-periodic orbit there, such as the limit of a compactness argument for a
family of such spheres once it is known to be a `C¹` solution of finite energy off its bubbling
points and the centres.

Let `v` be a `C¹` solution of the Floer equation on an open set `U` containing the part `s > T` of
an end, of finite energy on `U`, for data cylindrical beyond `T₀` on that end and structures
uniformly tame with respect to an injective immersion `e : M → F` on compact subsets of `U`. Read
through its affine map `A(w) = c + a w` (`A = id` on the output end), `v` is a finite-energy
solution on the end of `0`, respectively `∞`, of the pair of pants
(`TauCeti.Floer.mapsTo_and_mdifferentiableAt_and_contMDiffOn_comp_realChart_add_mul`,
`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_realChart_add_mul`,
`TauCeti.SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_realChart_add_mul`), and the end
theorem there (`exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_isOpen`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Manifold`) gives a `1`-periodic orbit `y` of
the end Hamiltonian and `σ_n → ∞` along which the end loops of `v` converge to `y`, pointwise in
`M` and uniformly after applying `e`. The structures are uniformly tame on the whole end because
they are those of one compact circle of the end, by periodicity in `t`.

If moreover the end Hamiltonian is `C⁴` with nondegenerate `1`-periodic orbits and the end
structures are `C³` in the charts of `M`, the end loops of `v` converge to a single orbit along the
whole end, with no bound on the derivative of `v` assumed. Read through `A` and the positive end
chart, `v` is a `C¹` finite-energy Floer half-cylinder with cylindrical data; elliptic regularity
(`TauCeti.SmoothTwoForm.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv`) makes it `C³`, so
finite energy bounds its derivative (`exists_forall_norm_fderiv_comp_le_of_floer`), and a
half-cylinder of bounded derivative converges to an isolated orbit
(`exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_of_isolated`). This applies to the
limits of compactness arguments, which are only known to be `C¹` off their bubbling points.

The Floer cylinders that break off along the ends between a sequence of solutions and its limit
are not treated here.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `exists_mem_periodicSolutions_tendstoUniformly_realChart_add_mul_endChart`: a finite-energy
  solution defined along the end of a puncture `q` read through an affine map `A(w) = c + a w`,
  `a ≠ 0`, in a closed manifold breaks off a `1`-periodic orbit there. Both theorems below are
  instances of it, and so is the output end recentred at `c` (`a = 1`, `q = ∞`).
* `exists_mem_periodicSolutions_tendstoUniformly_realChart_add_mul_endChart_atTop`: under `C⁴`
  and `C³` regularity of the end data and nondegeneracy of the orbits, the end loops of such a
  solution converge along the whole end to a single `1`-periodic orbit.
* `exists_mem_periodicSolutions_tendstoUniformly_realChart_add_mul_cylindricalEndLift_of_floer` and
  `exists_mem_periodicSolutions_tendstoUniformly_endChart_inf_of_floer`: a finite-energy solution
  defined along an input end, respectively the output end, of a sphere with moving input ends in a
  closed manifold breaks off a `1`-periodic orbit there.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on finite-energy Floer trajectories and their limits at the ends.
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold
open TauCeti.Complex (realChart realChart_apply)

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I ⊤ M] [CompactSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ω : SmoothTwoForm I M} {e : M → F}

omit [FiniteDimensional ℝ E] [CompactSpace M] in
/-- The data of an end read through an affine map `A(w) = c + a w`, `a ≠ 0`, under the hypotheses of
`exists_mem_periodicSolutions_tendstoUniformly_realChart_add_mul_endChart`. The end structures
`J_q(t, x)` are uniformly tame with respect to `e` for every `t`, being the structures on one
compact circle of the end, by periodicity in `t`. On the part `s > T` of the end of `q`, the
reading `v ∘ A` solves the Floer equation for the datum read through `A`, with finite energy. -/
private theorem endData_realChart_add_mul (hω : ω.IsNondegenerate) {K : ℂ → M → ℂ →L[ℝ] ℝ}
    {H : Puncture → ℝ → M → ℝ} {q : Puncture} {c a : ℂ} (ha : a ≠ 0) {T : ℝ}
    (hKH : ∀ w x, T ≤ q.endSign * (q.endCoord w).re →
      (K (c + a * w) x).comp (ContinuousLinearMap.mul ℝ ℂ a) =
        H q (q.endCoord w).im x • q.endAngularForm w)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) {U : Set (ℝ × ℝ)}
    (hU : IsOpen U)
    (hUq : ∀ ζ : ℝ × ℝ, T < ζ.1 → realChart (fun w ↦ c + a * w) (positiveEndChart q ζ) ∈ U)
    {v : ℝ × ℝ → M} (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v U)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJq : ∀ s t x, T ≤ s → J (realChart (fun w ↦ c + a * w) (positiveEndChart q (s, t))) x =
      Jq t x)
    (hJc : ∀ Q ⊆ U, IsCompact Q → ∃ κ > 0, ∀ z ∈ Q, ∀ x w,
      κ * ‖mvfderiv I e x w‖ ^ 2 ≤ hω.symplecticFormAt x w (J z x w))
    (hfl : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
      (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z).toLinearMap)
    (hE : ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z) ≠ ⊤) :
    (∃ κ > 0, ∀ t x w, κ * ‖mvfderiv I e x w‖ ^ 2 ≤ hω.symplecticFormAt x w (Jq t x w)) ∧
      (∀ z ∈ endRegion q T, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (realChart (fun w ↦ c + a * w) z) (v (realChart (fun w ↦ c + a * w) z)))
        (ω.perturbedMFDeriv
          (fun z x ↦ (K (c + a * equivRealProdCLM.symm z) x).comp
            (ContinuousLinearMap.mul ℝ ℂ a) 1)
          (fun z x ↦ (K (c + a * equivRealProdCLM.symm z) x).comp
            (ContinuousLinearMap.mul ℝ ℂ a) Complex.I)
          (v ∘ realChart fun w ↦ c + a * w) z).toLinearMap) ∧
      ∫⁻ z in endRegion q T, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ (K (c + a * equivRealProdCLM.symm z) x).comp
          (ContinuousLinearMap.mul ℝ ℂ a) 1)
        (fun z x ↦ (K (c + a * equivRealProdCLM.symm z) x).comp
          (ContinuousLinearMap.mul ℝ ℂ a) Complex.I) (v ∘ realChart fun w ↦ c + a * w) z) ≠ ⊤ := by
  set A := realChart fun w ↦ c + a * w
  have hHd (t : ℝ) : MDifferentiable I 𝓘(ℝ) (H q t) :=
    (hHs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable one_ne_zero
  obtain ⟨hmaps, hd, -⟩ :=
    mapsTo_and_mdifferentiableAt_and_contMDiffOn_comp_realChart_add_mul ha hHd hKH hU hUq le_rfl hv
  -- One circle `s = T + 1` of the end, a compact subset of `U`, carries every structure of the end.
  have hcirc : Continuous fun t : ℝ ↦ A (positiveEndChart q (T + 1, t)) :=
    (TauCeti.Complex.contDiff_realChart (n := 0) (by fun_prop)).continuous.comp
      ((contDiff_positiveEndChart q 0).continuous.comp (by fun_prop))
  obtain ⟨κ, hκ, hκQ⟩ := hJc _ (by rintro _ ⟨t, -, rfl⟩; exact hUq _ (by simp))
    (isCompact_Icc.image hcirc)
  have hJqper : Periodic Jq 1 := fun t ↦ funext fun x ↦ by
    rw [← hJq (T + 1) (t + 1) x (by linarith), ← hJq (T + 1) t x (by linarith),
      positiveEndChart_add_one]
  refine ⟨⟨κ, hκ, fun t x w ↦ ?_⟩, fun z hz ↦ ?_, ?_⟩
  · rw [← hJqper.apply_fract t, ← hJq (T + 1) _ x (by linarith)]
    exact hκQ _ ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, rfl⟩ x w
  · -- On the end the reading solves the Floer equation for the datum read through `A`.
    obtain ⟨hvz, hK1, hKI⟩ := hd _ (mem_image_of_mem _ hz)
    have hsymm := TauCeti.Complex.equivRealProdCLM_symm_realChart (fun w ↦ c + a * w) z
    exact isComplexLinearMap_perturbedMFDeriv_comp_realChart_add_mul hvz
      (by simpa only [hsymm] using hK1) (by simpa only [hsymm] using hKI) (hfl _ (hmaps hz))
  · -- The reading has the energy of `v` on its image, at most that on `U`.
    rw [setLIntegral_floerEnergyDensity_comp_realChart_add_mul ha
      (isOpen_endRegion q T).measurableSet hd]
    exact ne_top_of_le_ne_top hE (lintegral_mono_set hmaps.image_subset)

/-- **An end read through an affine map breaks off an orbit.** Let `A(w) = c + a w`, `a ≠ 0`, let
the datum `w ↦ K(A w) ∘ (a ·)` be `H_q(t) dt` beyond `T` on the end of `q`, and let `A` send the
part `s > T` of the positive end chart of `q` into an open set `U`. Let `v` be a `C¹` solution of
the Floer equation for `K` and `J` on `U`, of finite energy there, with `J` uniformly tame with
respect to `e` on compact subsets of `U`, and on the end read through `A` let `J` be a structure
`J_q(t, x)` beyond `T`. Then there are a `1`-periodic orbit `y` of `H_q` and `σ_n → ∞` such that
the loops `t ↦ v(A(φ_q(±σ_n, t)))` converge to `y`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_realChart_add_mul_endChart
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) {K : ℂ → M → ℂ →L[ℝ] ℝ}
    {H : Puncture → ℝ → M → ℝ} {q : Puncture} {c a : ℂ} (ha : a ≠ 0) {T : ℝ}
    (hKH : ∀ w x, T ≤ q.endSign * (q.endCoord w).re →
      (K (c + a * w) x).comp (ContinuousLinearMap.mul ℝ ℂ a) =
        H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hUq : ∀ ζ : ℝ × ℝ, T < ζ.1 → realChart (fun w ↦ c + a * w) (positiveEndChart q ζ) ∈ U)
    {v : ℝ × ℝ → M} (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v U)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJq : ∀ s t x, T ≤ s → J (realChart (fun w ↦ c + a * w) (positiveEndChart q (s, t))) x =
      Jq t x)
    (hJc : ∀ Q ⊆ U, IsCompact Q → ∃ κ > 0, ∀ z ∈ Q, ∀ x w,
      κ * ‖mvfderiv I e x w‖ ^ 2 ≤ hω.symplecticFormAt x w (J z x w))
    (hfl : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
      (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z).toLinearMap)
    (hE : ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z) ≠ ⊤) :
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      ∃ σ : ℕ → ℝ, Tendsto σ atTop atTop ∧
        TendstoUniformly (fun n t ↦ e (v (realChart (fun w ↦ c + a * w)
          (endChart q (q.endSign * σ n, t))))) (e ∘ y) atTop ∧
        ∀ t, Tendsto (fun n ↦ v (realChart (fun w ↦ c + a * w)
          (endChart q (q.endSign * σ n, t)))) atTop (𝓝 (y t)) := by
  set A := realChart fun w ↦ c + a * w
  have hHd (t : ℝ) : MDifferentiable I 𝓘(ℝ) (H q t) :=
    (hHs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable one_ne_zero
  obtain ⟨-, -, hcomp⟩ :=
    mapsTo_and_mdifferentiableAt_and_contMDiffOn_comp_realChart_add_mul ha hHd hKH hU hUq le_rfl hv
  obtain ⟨⟨κ, hκ, hJκ⟩, hfl', hEU⟩ :=
    endData_realChart_add_mul hω ha hKH hHs hU hUq hv hJq hJc hfl hE
  -- On the end the structures are the end structures, which are uniformly tame.
  have htame (z : ℝ × ℝ) (hz : z ∈ endRegion q T) (x : M) (w : TangentSpace I x) :
      κ * ‖mvfderiv I e x w‖ ^ 2 ≤ hω.symplecticFormAt x w (J (A z) x w) := by
    have hz' : J (A z) x = Jq (positiveEndCoord q z).2 x := by
      have h := hJq (positiveEndCoord q z).1 (positiveEndCoord q z).2 x (mem_endRegion.1 hz).2.le
      rwa [Prod.mk.eta, positiveEndChart_positiveEndCoord q (mem_endRegion.1 hz).1] at h
    rw [hz']
    exact hJκ _ x w
  obtain ⟨y, hy, -, σ, hσ, hconv, hpt⟩ :=
    hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_isOpen
      (K := fun w x ↦ (K (c + a * w) x).comp (ContinuousLinearMap.mul ℝ ℂ a)) q hKH hH hHs he
      isCompact_univ he_inj.injOn (fun p _ ↦ hde p) (isOpen_endRegion q T) hcomp
      (fun _ _ ↦ mem_univ _) (fun z ↦ J (A z) (v (A z))) hκ (fun z hz w ↦ htame z hz _ w) hfl'
      hEU (a := T) fun ζ hζ ↦ positiveEndChart_mem_endRegion q hζ
  exact ⟨y, hy, σ, hσ, hconv, hpt⟩

/-- **A finite-energy Floer solution breaks off an orbit along an input end of a sphere with moving
input ends.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, and let the datum `K` be
`H(t) dt` beyond `T₀` on the input end with centre `c` and scale `a ≠ 0`, read through its end lift
`z ↦ c + a φ₀(z)`, for a period-one `C¹` Hamiltonian `H`. Let `v` be a `C¹` solution of the Floer
equation for `K` and the structures `J` on an open set `U` containing the part `s > T` of that end,
of finite energy on `U`. Let `e : M → F` be an injective `C¹` immersion into a finite-dimensional
normed space, such as the Whitney embedding, let `J` be uniformly tame with respect to `e` on every
compact subset of `U`, and let `J` be a structure `J_in(t, x)` beyond `T₀` on the end. Then there
are a `1`-periodic orbit `y` of `H` and `σ_n → ∞` such that the loops
`t ↦ v(c + a φ₀(σ_n + i t))` converge to `y`, pointwise in `M` and uniformly after applying `e`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_realChart_add_mul_cylindricalEndLift_of_floer
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) {K : ℂ → M → ℂ →L[ℝ] ℝ} {c a : ℂ}
    (ha : a ≠ 0) {T₀ : ℝ} {Hin : ℝ → M → ℝ}
    (hKH : ∀ z x v, T₀ ≤ z.re →
      K (c + a * Puncture.zero.cylindricalEndLift z) x
          (a * (deriv Puncture.zero.cylindricalEndLift z * v)) = v.im * Hin z.im x)
    (hH : Periodic Hin 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hin))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {U : Set (ℝ × ℝ)} (hU : IsOpen U) {T : ℝ}
    (hUT : ∀ ζ : ℝ × ℝ, T < ζ.1 →
      realChart (fun z ↦ c + a * Puncture.zero.cylindricalEndLift z) ζ ∈ U)
    {v : ℝ × ℝ → M} (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v U)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jin : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s →
      J (realChart (fun z ↦ c + a * Puncture.zero.cylindricalEndLift z) (s, t)) x = Jin t x)
    (hJc : ∀ Q ⊆ U, IsCompact Q → ∃ κ > 0, ∀ z ∈ Q, ∀ x w,
      κ * ‖mvfderiv I e x w‖ ^ 2 ≤ hω.symplecticFormAt x w (J z x w))
    (hfl : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
      (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z).toLinearMap)
    (hE : ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z) ≠ ⊤) :
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hin t)) 1,
      ∃ σ : ℕ → ℝ, Tendsto σ atTop atTop ∧
        TendstoUniformly (fun n t ↦ e (v (realChart
          (fun z ↦ c + a * Puncture.zero.cylindricalEndLift z) (σ n, t)))) (e ∘ y) atTop ∧
        ∀ t, Tendsto (fun n ↦ v (realChart (fun z ↦ c + a * Puncture.zero.cylindricalEndLift z)
          (σ n, t))) atTop (𝓝 (y t)) := by
  set T' := max (max T₀ T) 1
  obtain ⟨y, hy, σ, hσ, hconv, hpt⟩ :=
    exists_mem_periodicSolutions_tendstoUniformly_realChart_add_mul_endChart hω
      (H := fun _ ↦ Hin) (q := .zero) ha (T := T')
      (fun w x hw ↦ comp_mul_eq_smul_endAngularForm (fun z x v hz ↦ hKH z x v (by simpa using hz))
        (fun hw0 ↦ by
          rw [hw0, Puncture.re_endCoord_endCenter, mul_zero] at hw
          linarith [le_max_right (max T₀ T) 1])
        ((le_max_left T₀ T).trans ((le_max_left _ 1).trans hw)) x)
      hH hHs he he_inj hde hU
      (fun ζ hζ ↦ by
        rw [realChart_add_mul_positiveEndChart_zero]
        exact hUT ζ (((le_max_right T₀ T).trans (le_max_left _ 1)).trans_lt hζ)) hv
      (fun s t x hs ↦ by
        rw [realChart_add_mul_positiveEndChart_zero]
        exact hJe s t x (((le_max_left T₀ T).trans (le_max_left _ 1)).trans hs)) hJc hfl hE
  simp only [Puncture.endSign_zero, one_mul, realChart_add_mul_endChart_zero] at hconv hpt
  exact ⟨y, hy, σ, hσ, hconv, hpt⟩

/-- **A finite-energy Floer solution breaks off an orbit along the output end of a sphere with
moving input ends.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, and let the datum
`K` be `H(t) dt` beyond `T₀` on the output end, read through its end lift `φ_∞`, for a period-one
`C¹` Hamiltonian `H`. Let `v` be a `C¹` solution of the Floer equation for `K` and the structures
`J` on an open set `U` containing the part `s > T` of the output end, of finite energy on `U`. Let
`e : M → F` be an injective `C¹` immersion into a finite-dimensional normed space, let `J` be
uniformly tame with respect to `e` on every compact subset of `U`, and let `J` be a structure
`J_out(t, x)` beyond `T₀` on the output end. Then there are a `1`-periodic orbit `y` of `H` and
`σ_n → ∞` such that the loops `t ↦ v(φ_∞(-σ_n, t))` converge to `y`, pointwise in `M` and
uniformly after applying `e`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_endChart_inf_of_floer
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) {K : ℂ → M → ℂ →L[ℝ] ℝ} {T₀ : ℝ}
    {Hout : ℝ → M → ℝ}
    (hKH : ∀ z x v, z.re ≤ -T₀ →
      K (Puncture.inf.cylindricalEndLift z) x (deriv Puncture.inf.cylindricalEndLift z * v) =
        v.im * Hout z.im x)
    (hH : Periodic Hout 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {U : Set (ℝ × ℝ)} (hU : IsOpen U) {T : ℝ}
    (hUT : ∀ s t, T < s → endChart .inf (-s, t) ∈ U)
    {v : ℝ × ℝ → M} (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v U)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart .inf (-s, t)) x = Jout t x)
    (hJc : ∀ Q ⊆ U, IsCompact Q → ∃ κ > 0, ∀ z ∈ Q, ∀ x w,
      κ * ‖mvfderiv I e x w‖ ^ 2 ≤ hω.symplecticFormAt x w (J z x w))
    (hfl : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
      (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z).toLinearMap)
    (hE : ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z) ≠ ⊤) :
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hout t)) 1,
      ∃ σ : ℕ → ℝ, Tendsto σ atTop atTop ∧
        TendstoUniformly (fun n t ↦ e (v (endChart .inf (-σ n, t)))) (e ∘ y) atTop ∧
        ∀ t, Tendsto (fun n ↦ v (endChart .inf (-σ n, t))) atTop (𝓝 (y t)) := by
  set T' := max (max T₀ T) 1
  -- The output end is read through the identity `w ↦ 0 + 1 w`.
  have hid (z : ℝ × ℝ) : realChart (fun w : ℂ ↦ 0 + 1 * w) z = z := by simp [realChart_apply]
  have hpos (s t : ℝ) : positiveEndChart .inf (s, t) = endChart .inf (-s, -t) := by
    rw [positiveEndChart_mk, Puncture.endSign_inf, neg_one_mul, neg_one_mul]
  obtain ⟨y, hy, σ, hσ, hconv, hpt⟩ :=
    exists_mem_periodicSolutions_tendstoUniformly_realChart_add_mul_endChart hω
      (H := fun _ ↦ Hout) (q := .inf) (c := 0) (a := 1) one_ne_zero (T := T')
      (Jq := fun t ↦ Jout (-t))
      (fun w x hw ↦ comp_mul_eq_smul_endAngularForm
        (fun z x v hz ↦ by
          simpa using hKH z x v (by simp only [Puncture.endSign_inf] at hz; linarith))
        (fun hw0 ↦ by
          rw [hw0, Puncture.re_endCoord_endCenter, mul_zero] at hw
          linarith [le_max_right (max T₀ T) 1])
        ((le_max_left T₀ T).trans ((le_max_left _ 1).trans hw)) x)
      hH hHs he he_inj hde hU
      (fun ⟨s, t⟩ hζ ↦ by
        rw [hid, hpos]
        exact hUT _ _ (((le_max_right T₀ T).trans (le_max_left _ 1)).trans_lt hζ)) hv
      (fun s t x hs ↦ by
        rw [hid, hpos]
        exact hJe s (-t) x (((le_max_left T₀ T).trans (le_max_left _ 1)).trans hs)) hJc hfl hE
  simp only [Puncture.endSign_inf, neg_one_mul, hid] at hconv hpt
  exact ⟨y, hy, σ, hσ, hconv, hpt⟩


/-! ### Convergence along the whole end -/

omit [CompactSpace M] in
/-- The end of `q` read through an affine map `A(w) = c + a w` and the positive end chart, under the
hypotheses of `exists_mem_periodicSolutions_tendstoUniformly_realChart_add_mul_endChart_atTop`.
Beyond `T`, `u = v ∘ A ∘ φ'_q` is a `C³` Floer half-cylinder of period one in `t` for the end
Hamiltonian `H'_q(t) dt` and the structures `J_q(t)`, of finite energy over `(T, ∞) × [0, 1]`, and
the end structures are uniformly tame with respect to `e`. It is `C¹` by the regularity of `v`, and
`C³` by elliptic regularity, since its data are `C³` in the charts of `M`. -/
private theorem halfCylinder_realChart_add_mul_positiveEndChart [I.Boundaryless]
    (hω : ω.IsNondegenerate) {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {q : Puncture}
    {c a : ℂ} (ha : a ≠ 0) {T : ℝ}
    (hKH : ∀ w x, T ≤ q.endSign * (q.endCoord w).re →
      (K (c + a * w) x).comp (ContinuousLinearMap.mul ℝ ℂ a) =
        H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hUq : ∀ ζ : ℝ × ℝ, T < ζ.1 → realChart (fun w ↦ c + a * w) (positiveEndChart q ζ) ∈ U)
    {v : ℝ × ℝ → M} (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v U)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJq : ∀ s t x, T ≤ s → J (realChart (fun w ↦ c + a * w) (positiveEndChart q (s, t))) x =
      Jq t x)
    (hJqs : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jq z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hJc : ∀ Q ⊆ U, IsCompact Q → ∃ κ > 0, ∀ z ∈ Q, ∀ x w,
      κ * ‖mvfderiv I e x w‖ ^ 2 ≤ hω.symplecticFormAt x w (J z x w))
    (hfl : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
      (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z).toLinearMap)
    (hE : ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z) ≠ ⊤) :
    (∃ κ > 0, ∀ t x w, κ * ‖mvfderiv I e x w‖ ^ 2 ≤ hω.symplecticFormAt x w (Jq t x w)) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 ((v ∘ realChart fun w ↦ c + a * w) ∘ positiveEndChart q)
        (Ioi T ×ˢ univ) ∧
      (∀ s, T < s → Periodic
        (fun t ↦ ((v ∘ realChart fun w ↦ c + a * w) ∘ positiveEndChart q) (s, t)) 1) ∧
      (∀ z ∈ Ioi T ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jq z.2 (((v ∘ realChart fun w ↦ c + a * w) ∘ positiveEndChart q) z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          ((v ∘ realChart fun w ↦ c + a * w) ∘ positiveEndChart q) z).toLinearMap) ∧
      ∫⁻ z in Ioi T ×ˢ Icc 0 1, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2)
        ((v ∘ realChart fun w ↦ c + a * w) ∘ positiveEndChart q) z) ≠ ⊤ := by
  set A := realChart fun w ↦ c + a * w
  have hHd (t : ℝ) : MDifferentiable I 𝓘(ℝ) (H q t) :=
    (hHs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by norm_num)
  obtain ⟨-, -, hcomp⟩ :=
    mapsTo_and_mdifferentiableAt_and_contMDiffOn_comp_realChart_add_mul ha hHd hKH hU hUq le_rfl hv
  obtain ⟨hκ, hfl', hEU⟩ :=
    endData_realChart_add_mul hω ha hKH (hHs.of_le (by norm_num)) hU hUq hv hJq hJc hfl hE
  have hmem (z : ℝ × ℝ) (hz : z ∈ Ioi T ×ˢ (univ : Set ℝ)) :
      positiveEndChart q z ∈ endRegion q T :=
    positiveEndChart_mem_endRegion q hz.1
  -- On the end the reading solves the half-cylinder equation for `H'_q(t) dt` and `J_q(t)`.
  have hufl (z : ℝ × ℝ) (hz : z ∈ Ioi T ×ˢ (univ : Set ℝ)) :
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jq z.2 ((v ∘ A) (positiveEndChart q z)))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          ((v ∘ A) ∘ positiveEndChart q) z).toLinearMap := by
    have h := isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart hKH hH hHd
      (mem_Ioi.1 hz.1).le ((hcomp.contMDiffAt ((isOpen_endRegion q T).mem_nhds (hmem z hz))
        ).mdifferentiableAt one_ne_zero) (hfl' _ (hmem z hz))
    have hJz : J (A (positiveEndChart q z)) = Jq z.2 := funext fun x ↦ by
      simpa only [Prod.mk.eta] using hJq z.1 z.2 x (mem_Ioi.1 hz.1).le
    rwa [hJz] at h
  -- Its data `H'_q(t) dt` and `J_q(t)` are `C³` in the charts, so by elliptic regularity it is
  -- `C³`.
  have hX (α : M) : ContDiffOn ℝ 3
      (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ positiveEndHamiltonian H q z.2)
      ((Ioi T ×ˢ univ) ×ˢ (extChartAt I α).target) :=
    hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 3) (fun _ _ _ ↦
      ((contMDiff_uncurry_positiveEndHamiltonian hHs).comp
        ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)).contMDiffAt) α
  refine ⟨hκ, ω.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv (isOpen_Ioi.prod isOpen_univ)
      (fun α ↦ (hJqs α).mono (prod_mono (subset_univ _) subset_rfl))
      (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_zero ω α) hX
      (hcomp.comp (contDiff_positiveEndChart q 1).contMDiff.contMDiffOn hmem) hufl,
    fun _ _ t ↦ by simp only [comp_apply, positiveEndChart_add_one], hufl, ?_⟩
  exact ne_top_of_le_ne_top hEU (setLIntegral_floerEnergyDensity_comp_positiveEndChart_le_of_isOpen
    q hKH hH hHd (isOpen_endRegion q T) (hcomp.mdifferentiableOn one_ne_zero) le_rfl
    fun ζ hζ ↦ positiveEndChart_mem_endRegion q hζ)

/-- **An end read through an affine map converges to a nondegenerate orbit along the whole end.**
Let `ω` be a nondegenerate two-form on a closed boundaryless manifold `M`. Let `A(w) = c + a w`,
`a ≠ 0`, let the datum `w ↦ K(A w) ∘ (a ·)` be `H_q(t) dt` beyond `T` on the end of `q`, for a
period-one `C⁴` Hamiltonian `H_q` all of whose `1`-periodic orbits are nondegenerate, and let `A`
send the part `s > T` of the positive end chart of `q` into an open set `U`. Let `v` be a `C¹`
solution of the Floer equation for `K` and `J` on `U`, of finite energy there, with `J` uniformly
tame with respect to an injective `C¹` immersion `e : M → F` on compact subsets of `U`, and on the
end read through `A` let `J` be a structure `J_q(t, x)` beyond `T`, `C³` in the charts of `M`. Then
the loops `t ↦ v(A(φ_q(±s, t)))` converge, as `s → ∞`, to a single `1`-periodic orbit `y` of `H_q`,
pointwise in `M` and uniformly after applying `e`. No bound on the derivative of `v` is assumed. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_realChart_add_mul_endChart_atTop
    [I.Boundaryless] [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) {K : ℂ → M → ℂ →L[ℝ] ℝ}
    {H : Puncture → ℝ → M → ℝ} {q : Puncture} {c a : ℂ} (ha : a ≠ 0) {T : ℝ}
    (hKH : ∀ w x, T ≤ q.endSign * (q.endCoord w).re →
      (K (c + a * w) x).comp (ContinuousLinearMap.mul ℝ ℂ a) =
        H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    (hnd : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (y 0))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hUq : ∀ ζ : ℝ × ℝ, T < ζ.1 → realChart (fun w ↦ c + a * w) (positiveEndChart q ζ) ∈ U)
    {v : ℝ × ℝ → M} (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v U)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJq : ∀ s t x, T ≤ s → J (realChart (fun w ↦ c + a * w) (positiveEndChart q (s, t))) x =
      Jq t x)
    (hJqs : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jq z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hJc : ∀ Q ⊆ U, IsCompact Q → ∃ κ > 0, ∀ z ∈ Q, ∀ x w,
      κ * ‖mvfderiv I e x w‖ ^ 2 ≤ hω.symplecticFormAt x w (J z x w))
    (hfl : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
      (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z).toLinearMap)
    (hE : ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z) ≠ ⊤) :
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      TendstoUniformly (fun s t ↦ e (v (realChart (fun w ↦ c + a * w)
        (endChart q (q.endSign * s, t))))) (e ∘ y) atTop ∧
      ∀ t, Tendsto (fun s ↦ v (realChart (fun w ↦ c + a * w)
        (endChart q (q.endSign * s, t)))) atTop (𝓝 (y t)) := by
  set u := (v ∘ realChart fun w ↦ c + a * w) ∘ positiveEndChart q
  obtain ⟨⟨κ, hκ, hJκ⟩, hu, hper, hufl, huE⟩ := halfCylinder_realChart_add_mul_positiveEndChart
    hω ha hKH hH hHs hU hUq hv hJq hJqs hJc hfl hE
  -- The `C³` half-cylinder `u` has bounded derivative beyond `T + 1`.
  have hX (α : M) : ContDiffOn ℝ 2
      (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ positiveEndHamiltonian H q z.2)
      (univ ×ˢ (extChartAt I α).target) :=
    hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2) (fun _ _ _ ↦
      ((contMDiff_uncurry_positiveEndHamiltonian (hHs.of_le (by norm_num))).comp
        ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)).contMDiffAt) α
  obtain ⟨C, hC⟩ := hω.exists_forall_norm_fderiv_comp_le_of_floer
    (contMDiff_uncurry_positiveEndHamiltonian (hHs.of_le (by norm_num)))
    (periodic_positiveEndHamiltonian hH) (fun α ↦ (hJqs α).of_le (by norm_num)) hX he he_inj hde
    hκ hJκ hu hper hufl huE (lt_add_one T)
  -- The orbits of `H_q` are isolated, hence so are those of `H'_q`, and `u` converges to one.
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  have hiso := forall_mem_periodicSolutions_positiveEndHamiltonian_eventually_eq
    (hω.forall_mem_periodicSolutions_hamiltonianVectorField_eventually_eq
      (hHs.of_le (by norm_num)) (K := univ) fun y hy _ ↦ hnd y hy)
  have hsub : Ioi (T + 1) ⊆ Ioi T := Ioi_subset_Ioi (lt_add_one T).le
  obtain ⟨x, hx, -, hconv, hpt⟩ :=
    hω.exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_of_isolated
      (contMDiff_uncurry_positiveEndHamiltonian (hHs.of_le (by norm_num)))
      (periodic_positiveEndHamiltonian hH) he isCompact_univ he_inj.injOn (fun p _ ↦ hde p)
      ((hu.of_le (by norm_num)).mono (prod_mono hsub subset_rfl)) (fun s hs ↦ hper s (hsub hs))
      (fun _ _ _ ↦ mem_univ _) (fun z ↦ Jq z.2 (u z)) hκ (fun z _ w ↦ hJκ z.2 (u z) w)
      (fun z hz ↦ by
        have h := (ω.isComplexLinearMap_perturbedMFDeriv_iff (fun _ _ ↦ 0)
          (fun w ↦ positiveEndHamiltonian H q w.2) u z (Jq z.2 (u z))).1
            (hufl z ⟨hsub hz.1, mem_univ _⟩)
        simpa only [hamiltonianVectorField_const, Pi.zero_apply, sub_zero] using h)
      ((lintegral_mono_set (prod_mono hsub subset_rfl)).trans_lt huE.lt_top).ne
      (fun z hz ↦ hC z (mem_Ioi.1 hz.1).le) hiso
  -- Read with the time `±t` of the end, the orbit of `H'_q` is an orbit of `H_q`.
  refine ⟨_, mem_periodicSolutions_comp_endSign_mul hx, ?_, fun t ↦ ?_⟩
  · rw [funext fun s ↦ comp_endChart_eq_comp_positiveEndChart
      (fun z ↦ e (v (realChart (fun w ↦ c + a * w) z))) q s]
    exact hconv.comp _
  · simp only [endChart_eq_positiveEndChart]
    exact hpt (q.endSign * t)

end TauCeti.SmoothTwoForm.IsNondegenerate
