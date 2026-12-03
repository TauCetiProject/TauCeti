/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Affine
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Manifold
import TauCeti.Algebra.Order.Floor.Ring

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

For nondegenerate end orbits and data `C³` in the charts of `M`, the end loops converge to a
single orbit along the whole end
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.MovingEnds.Closed`). The Floer cylinders that
break off along the ends between a sequence of solutions and its limit are not treated here.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `exists_mem_periodicSolutions_tendstoUniformly_realChart_add_mul_endChart`: a finite-energy
  solution defined along the end of a puncture `q` read through an affine map `A(w) = c + a w`,
  `a ≠ 0`, in a closed manifold breaks off a `1`-periodic orbit there. Both theorems below are
  instances of it, and so is the output end recentred at `c` (`a = 1`, `q = ∞`).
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
  obtain ⟨hmaps, hd, hcomp⟩ :=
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
  have htame (z : ℝ × ℝ) (hz : z ∈ endRegion q T) (x : M) (w : TangentSpace I x) :
      κ * ‖mvfderiv I e x w‖ ^ 2 ≤ hω.symplecticFormAt x w (J (A z) x w) := by
    set t := (positiveEndCoord q z).2
    have hz' : J (A z) x = Jq t x := by
      have h := hJq (positiveEndCoord q z).1 t x (mem_endRegion.1 hz).2.le
      rwa [Prod.mk.eta, positiveEndChart_positiveEndCoord q (mem_endRegion.1 hz).1] at h
    rw [hz', ← hJqper.apply_fract t, ← hJq (T + 1) _ x (by linarith)]
    exact hκQ _ ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, rfl⟩ x w
  -- The reading `v ∘ A` on the end of `q` has the energy of `v` on its image, at most that on `U`.
  have hEU : ∫⁻ z in endRegion q T, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ (K (c + a * equivRealProdCLM.symm z) x).comp (ContinuousLinearMap.mul ℝ ℂ a) 1)
      (fun z x ↦ (K (c + a * equivRealProdCLM.symm z) x).comp (ContinuousLinearMap.mul ℝ ℂ a)
        Complex.I) (v ∘ A) z) ≠ ⊤ := by
    rw [setLIntegral_floerEnergyDensity_comp_realChart_add_mul ha
      (isOpen_endRegion q T).measurableSet hd]
    exact ne_top_of_le_ne_top hE (lintegral_mono_set hmaps.image_subset)
  -- On the end the reading solves the Floer equation for the datum read through `A`.
  have hfl' (z : ℝ × ℝ) (hz : z ∈ endRegion q T) := by
    obtain ⟨hvz, hK1, hKI⟩ := hd _ (mem_image_of_mem _ hz)
    have hsymm := TauCeti.Complex.equivRealProdCLM_symm_realChart (fun w ↦ c + a * w) z
    exact isComplexLinearMap_perturbedMFDeriv_comp_realChart_add_mul hvz
      (by simpa only [hsymm] using hK1) (by simpa only [hsymm] using hKI) (hfl _ (hmaps hz))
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


end TauCeti.SmoothTwoForm.IsNondegenerate
